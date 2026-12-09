-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.LinearAlgebra.Onsager.LeeDiagonalizability

theorem wishpool_solution : wishpool_target_prop := by
  dsimp only [wishpool_target_prop]
  intro F _ _ _ V _ _ _ _ _ _ _ k
  exact LeeOnsager.source_families_act_diagonalizably (F := F) (V := V) k
