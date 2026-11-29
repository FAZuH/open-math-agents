import FormalConjectures.Millennium.PvsNP
open ComplexityTheory Turing
theorem OMA.solution : type_of% @ComplexityTheory.coP_eq_P := by
  have c (L) (h : L ∈ P) : Lᶜ ∈ P := by
    obtain ⟨M⟩ := h
    refine ⟨{ M with
      outputAlphabet := M.outputAlphabet.trans Equiv.boolNot
      outputsFun := fun a => ?_ }⟩
    simpa [Equiv.boolNot, BitstringEncoding.toEncoding] using M.outputsFun a
  ext L
  exact ⟨fun h => compl_compl L ▸ c _ h, c L⟩
