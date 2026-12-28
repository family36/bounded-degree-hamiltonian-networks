import U11FetchPlan
import D300FetchLookup

/- Agreement with the actual eight-entry physical plan, including an
   absent gate, padding, and an address beyond the end of the slot. -/
namespace ReturnFocus.U11Fetch
export D300Fetch (emit lookup_eq swaps candidates count swap_mem access_mem mux_mem
  emit_mem lookup_mem)

#check lookup_mem
#print axioms lookup_eq
#print axioms count
#print axioms swap_mem
#print axioms access_mem
#print axioms mux_mem
#print axioms emit_mem
#print axioms lookup_mem
end ReturnFocus.U11Fetch
