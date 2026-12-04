import ValueQueryModel
import SearchQueryModel

/-! User-facing entry point. These are the complete query and batch lower
bounds for estimating the value and for ordinary approximate Nash search.
The proof dependencies are inspected transitively by each axiom command. -/

#print axioms Paper01.ValueQueryModel.value_query_lower
#print axioms Paper01.ValueQueryModel.value_batch_order
#print axioms Paper01.SearchQueryModel.search_query_lower
#print axioms Paper01.SearchQueryModel.search_batch_order
