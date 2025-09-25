package fuzzer.cypher.fuzzer

import fuzzer.FuzzerBase
import fuzzer.cypher.extension.addLimit
import fuzzer.cypher.extension.direction
import fuzzer.cypher.extension.inverse
import fuzzer.cypher.schema.elements.CypherNode
import fuzzer.cypher.schema.elements.CypherRelationship
import fuzzer.cypher.statement.CypherRelationshipType
import fuzzer.cypher.statement.CypherStatementGenerator
import fuzzer.dictionary.word.randomWord
import fuzzer.extension.enumValueOf
import fuzzer.extension.randomOrElse
import org.neo4j.cypherdsl.core.*

/**
 * [fuzzer.Fuzzer] base for Cypher
 */
abstract class CypherFuzzerBase(open val settings: CypherFuzzerSettings) : FuzzerBase<String>(settings) {

    /**
     * Instance of [CypherStatementGenerator]
     */
    protected val cypherStatementGenerator by lazy { CypherStatementGenerator(random) }

    /**
     * Returns a [List] of [CypherNode]s
     */
    abstract fun getNodes(): List<CypherNode>

    private fun getNodePairs(nodes: List<CypherNode>): List<Pair<CypherNode, Node>> {
        return (0..nodes.count()).map {
            val node = nodes.random(random)
            Pair(node, cypherStatementGenerator.createNode(node))
        }
    }

    /**
     * Returns a [List] of [CypherRelationship]s
     */
    abstract fun getRelationships(vararg nodePairs: Pair<CypherNode, Node>): List<CypherRelationship>

    private fun getRelationshipPairsWithNodeLabels(
        relationships: List<CypherRelationship>,
        nodePairs: List<Pair<CypherNode, Node>>
    ): List<Pair<CypherRelationship, Relationship>> {

        return relationships.flatMap { relationship ->
            CypherRelationshipType.entries.flatMap { relationshipType ->

                val ingoingNodes = nodePairs.filter { nPair ->
                    nPair.first.relations.any { (label, direction, _) ->
                        label == relationship.label &&
                                (direction == relationshipType.direction() ||
                                        relationshipType == CypherRelationshipType.BIDIRECTIONAL)
                    }
                }

                val outgoingNodes = nodePairs.filter { nPair ->
                    nPair.first.relations.any { (label, direction, otherLabel) ->
                        label == relationship.label &&
                                (direction == relationshipType.direction().inverse() ||
                                        relationshipType == CypherRelationshipType.BIDIRECTIONAL) &&
                                ingoingNodes.any { it.first.label == otherLabel }
                    }
                }

                ingoingNodes.flatMap { inNode ->
                    val inOutMatches = outgoingNodes.filter { outNode -> outNode.first.label == inNode.first.label  }
                    inOutMatches.map { it ->
                        Pair(
                            relationship,
                            cypherStatementGenerator.createRelationship(
                            relationshipType,
                            relationship,
                            inNode.second,
                            it.second
                            )
                        )
                    }
                }
            }
        }
    }

    private fun getRelationshipPairs(
        relationships: List<CypherRelationship>,
        nodePairs: List<Pair<CypherNode, Node>>
    ): MutableList<Pair<CypherRelationship, Relationship>> {

        fun getEmptyNode(): Node = Cypher.anyNode(String.randomWord(random))

        return relationships.map { relationship ->
            val relationshipType = random.enumValueOf<CypherRelationshipType>()

            val ingoingNode = nodePairs
                .filter { node -> node.first.relations.any { r -> r.first == relationship.label && (r.second == relationshipType.direction() || relationshipType == CypherRelationshipType.BIDIRECTIONAL) } }
                .randomOrElse(random, Pair(CypherNode("", emptyList()), getEmptyNode()))

            val outgoingNode = nodePairs
                .filter { node ->
                    node.first.relations.any { r ->
                        r.first == relationship.label && (r.second == relationshipType.direction()
                            .inverse() || relationshipType == CypherRelationshipType.BIDIRECTIONAL) && r.third == ingoingNode.first.label
                    }
                }
                .randomOrElse(random, Pair(CypherNode("", emptyList()), getEmptyNode()))

            Pair(
                relationship, cypherStatementGenerator.createRelationship(
                    relationshipType,
                    relationship,
                    ingoingNode.second,
                    outgoingNode.second,
                )
            )
        } as MutableList<Pair<CypherRelationship, Relationship>>
    }

    private fun getMatchStatement(nodes: List<Node>, relationships: List<Relationship>): List<PatternElement> =
        cypherStatementGenerator
            .generateMatchExpression(
                *nodes
                    .toTypedArray(),
                *relationships
                    .toTypedArray(),
            )

    /**
     * Returns the nodes used in MATCH clause
     */
    abstract fun getNodesInMatch(nodes: List<Pair<CypherNode, Node>>): List<Pair<CypherNode, Node>>

    /**
     * Returns the relationships used in MATCH clause
     */
    abstract fun getRelationshipsInMatch(relationships: List<Pair<CypherRelationship, Relationship>>, requireNodeLabels: Boolean = false): List<Pair<CypherRelationship, Relationship>>

    /**
     * Returns the condition of the WHERE clause
     */
    open fun getCondition(
        nodes: List<Pair<CypherNode, Node>>,
        relationships: List<Pair<CypherRelationship, Relationship>>
    ): Condition = Cypher.noCondition()

    /**
     * Returns the nodes and relationships used the RETURN clause
     */
    abstract fun getReturn(
        nodes: List<Pair<CypherNode, Node>>,
        relationships: List<Pair<CypherRelationship, Relationship>>
    ): List<PropertyContainer>

    /**
     * Generates the Cypher query
     */
    open fun generateCypherStatement(): ResultStatement {
        val nodes = getNodes()
        val nodePairs = getNodePairs(nodes)

        val relationships = getRelationships(*nodePairs.toTypedArray())

        val nodesInMatch = getNodesInMatch(nodePairs)

        val relationshipPairs = getRelationshipPairs(relationships, nodePairs)
        val relationshipPairsWitNodeLabels = mutableListOf<Pair<CypherRelationship, Relationship>>()

        // ensure that at least one node has a label so a condition can be made
        if (nodesInMatch.isEmpty() && relationshipPairs.all { it -> it.second.left.labels.all { it.value.isBlank() } && it.second.right.labels.all { it.value.isBlank() } }) {
            relationshipPairsWitNodeLabels.addAll(getRelationshipPairsWithNodeLabels(relationships, nodePairs))
            relationshipPairs.addAll(relationshipPairsWitNodeLabels.filter { it.second.right.labels.any { l -> !l.value.isEmpty() } || it.second.left.labels.any { l -> !l.value.isEmpty() } })
        }

        val relationshipsInMatch = getRelationshipsInMatch(relationshipPairs, nodesInMatch.isEmpty())
        val relationshipsInMatchWithNodeLabels = relationshipsInMatch.filter { r -> r.second.left.labels.any { it.value.isNotBlank() } || r.second.right.labels.any { it.value.isNotBlank() } }

        val nodesReferencedInMatch = (nodesInMatch +
                relationshipsInMatchWithNodeLabels
                    .map { nodePairs.firstOrNull { node -> node.second.symbolicName == it.second.left.symbolicName } } +
                relationshipsInMatchWithNodeLabels
                    .map { nodePairs.firstOrNull { node -> node.second.symbolicName == it.second.right.symbolicName } }
                )
                .filterNotNull()

        // clear used identifiers
        cypherStatementGenerator.clearUsedIdentifiers()

        return Cypher
            .match(getMatchStatement(nodesInMatch.map { it.second }, relationshipsInMatch.map { it.second }))
            .where(getCondition(nodesReferencedInMatch.filter { it.first.label.isNotBlank() }, relationshipsInMatch.filter { it.first.label.isNotBlank() }))
            .returning(*getReturn(nodesReferencedInMatch, relationshipsInMatch).toTypedArray())
            .addLimit(random)
            .build()
    }

    override fun fuzz(): Sequence<String> = generateSequence {
        generateCypherStatement().cypher
    }
}