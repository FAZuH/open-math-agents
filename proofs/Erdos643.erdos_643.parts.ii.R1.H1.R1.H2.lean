import OMAReductions.R_Erdos643_erdos_643_parts_ii_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos643_erdos_643_parts_ii_R1_H1_R1.H2 := by
  intro n H _ h
  calc H.card ≤ (((Finset.univ : Finset (Fin n)).powersetCard 2).filter
        fun p => ∃ e ∈ H, p ⊆ e).card := h H fun _ he => he
       _ ≤ _ := Finset.card_filter_le _ _
       _ = n.choose 2 := by simp
