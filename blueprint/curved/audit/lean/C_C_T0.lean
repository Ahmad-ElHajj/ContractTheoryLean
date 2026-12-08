import CurvedContracts.Showcase
open Domains.Economics.HiddenAction LinearContractTheory CurvedContracts
#check @port_observation3_example
#print IsObservation3Example
#check @StdSimplex.single
#check @MathlibExt.Economics.ExpectedUtility.expectedUtility
example : (5 : ℕ) / 2 * (1:ℝ) = 2 := by norm_num
