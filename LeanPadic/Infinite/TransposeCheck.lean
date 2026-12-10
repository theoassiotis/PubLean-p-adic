import LeanPadic.Infinite.Transpose
#print axioms PadicHua.ergodicLaw_map_transpose
#print axioms PadicHua.isInvariant_of_transpose_left
#check PadicHua.ergodicLaw_map_transpose
#check PadicHua.isInvariant_of_transpose_left
example (p : ℕ) [Fact p.Prime] (k : PadicHua.Delta) :
    (PadicHua.ergodicLaw p k).map (fun Z : PadicHua.InfMat p => fun i j => Z j i) =
      PadicHua.ergodicLaw p k := PadicHua.ergodicLaw_map_transpose p k
example (p : ℕ) [Fact p.Prime] (μ : MeasureTheory.Measure (PadicHua.InfMat p))
    (hT : μ.map (fun Z : PadicHua.InfMat p => fun i j => Z j i) = μ)
    (hL : ∀ (N : ℕ) (B : PadicHua.IntegralGL p N), μ.map (PadicHua.leftAction p B) = μ) :
    PadicHua.IsInvariant p μ := PadicHua.isInvariant_of_transpose_left p μ hT hL
