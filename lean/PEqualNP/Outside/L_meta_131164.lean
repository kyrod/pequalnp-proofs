import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131164_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [3, 11]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [0, 13]⟩, ⟨.and, [14, 15]⟩, ⟨.not, [16]⟩, ⟨.or, [8, 17]⟩], 18⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_131164_aux

open PEqualNP.Outside.L_meta_131164_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_131164 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9619835655446102239 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) := by
  refine ⟨witness, basis, by decide, ?_⟩
  decide +kernel
