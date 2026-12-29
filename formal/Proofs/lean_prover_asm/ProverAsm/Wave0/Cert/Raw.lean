import ProverAsm.Wave0.Cert.RawRun

/-!
# The sections in order of address (depends on the pinned lists)

`raw_chain`: each of the 1,687 sections ends at or before the next one starts, and the last below `2 ^ 64`. The folded
tables' lengths (`run_k`) and the sort (`srt_k`) are certified in chunks.
-/

namespace Wave0.Cert

noncomputable section

open Lean Meta Elab Command NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge Wave0.Host

theorem run_zero {ks ls : List (Nat × Nat)} : foldF ks 0 (ks.take 0) = ls.take 0 := rfl

section
-- closed for the elaborator
attribute [local irreducible] roKs runLit

theorem run_all : foldF roKs 0 roKs = runLit := by
  have h := and_split run_len
  have e1 := Nat.eq_of_beq_eq_true h.1
  have e2 := Nat.eq_of_beq_eq_true h.2
  have hl : ∀ a, a ≤ 751 → Nat.ble a roKs.length = true := fun a ha => by rw [e1]; exact Nat.ble_eq.mpr ha
  have h1 := run_step (b := 25) run_zero (hl 0 (by omega)) run_0 rfl
  have h2 := run_step (b := 50) h1 (hl 25 (by omega)) run_1 rfl
  have h3 := run_step (b := 75) h2 (hl 50 (by omega)) run_2 rfl
  have h4 := run_step (b := 100) h3 (hl 75 (by omega)) run_3 rfl
  have h5 := run_step (b := 125) h4 (hl 100 (by omega)) run_4 rfl
  have h6 := run_step (b := 150) h5 (hl 125 (by omega)) run_5 rfl
  have h7 := run_step (b := 175) h6 (hl 150 (by omega)) run_6 rfl
  have h8 := run_step (b := 200) h7 (hl 175 (by omega)) run_7 rfl
  have h9 := run_step (b := 225) h8 (hl 200 (by omega)) run_8 rfl
  have h10 := run_step (b := 250) h9 (hl 225 (by omega)) run_9 rfl
  have h11 := run_step (b := 275) h10 (hl 250 (by omega)) run_10 rfl
  have h12 := run_step (b := 300) h11 (hl 275 (by omega)) run_11 rfl
  have h13 := run_step (b := 325) h12 (hl 300 (by omega)) run_12 rfl
  have h14 := run_step (b := 350) h13 (hl 325 (by omega)) run_13 rfl
  have h15 := run_step (b := 375) h14 (hl 350 (by omega)) run_14 rfl
  have h16 := run_step (b := 400) h15 (hl 375 (by omega)) run_15 rfl
  have h17 := run_step (b := 425) h16 (hl 400 (by omega)) run_16 rfl
  have h18 := run_step (b := 450) h17 (hl 425 (by omega)) run_17 rfl
  have h19 := run_step (b := 475) h18 (hl 450 (by omega)) run_18 rfl
  have h20 := run_step (b := 500) h19 (hl 475 (by omega)) run_19 rfl
  have h21 := run_step (b := 525) h20 (hl 500 (by omega)) run_20 rfl
  have h22 := run_step (b := 550) h21 (hl 525 (by omega)) run_21 rfl
  have h23 := run_step (b := 575) h22 (hl 550 (by omega)) run_22 rfl
  have h24 := run_step (b := 600) h23 (hl 575 (by omega)) run_23 rfl
  have h25 := run_step (b := 625) h24 (hl 600 (by omega)) run_24 rfl
  have h26 := run_step (b := 650) h25 (hl 625 (by omega)) run_25 rfl
  have h27 := run_step (b := 675) h26 (hl 650 (by omega)) run_26 rfl
  have h28 := run_step (b := 700) h27 (hl 675 (by omega)) run_27 rfl
  have h29 := run_step (b := 725) h28 (hl 700 (by omega)) run_28 rfl
  have h30 := run_step (b := 750) h29 (hl 725 (by omega)) run_29 rfl
  have h31 := run_step (b := 775) h30 (hl 750 (by omega)) run_30 rfl
  rwa [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at h31

end

/-- All sections, in the checker's order: address and length. -/
noncomputable def rawLit : List (Nat × Nat) := codeLit ++ (runLit ++ (got0.map (fun x => (x.2, 8)) ++ (relLit.map tail2 ++
  (daLit.map tail2 ++ dtpoff0.map (fun x => (x.2, 0))))))

theorem raw_lit : (lay0.rawSections pinnedSpec).map keyOf = rawLit := by
  have hro : (pinnedSpec.rodataSecs.zip lay0.rodataAddrs).map tabKey = roKs := by
    unfold roKs
    rw [← ro_lit, List.map_map]
    rfl
  have hrel : (pinnedSpec.relroSecs.zip lay0.relroAddrs).map (fun x => (x.2, sizeOf x.1.2)) = relLit.map tail2 := by
    rw [← rel_lit, List.map_map]
    rfl
  have hda : (pinnedSpec.dataSecs.zip lay0.dataAddrs).map (fun x => (x.2, sizeOf x.1.2)) = daLit.map tail2 := by
    rw [← da_lit, List.map_map]
    rfl
  have hco : ((pinnedSpec.codeFns.zip lay0.codeAddrs).zip lay0.instrSizes).map
      (fun x => (x.1.2, x.2.foldl (· + ·) 0)) = codeLit := pairsEq_eq raw_code
  rw [rawKeys_eq rfl, hro, hrel, hda, hco, run_all]
  rfl

/-- The sorted sections from the index `a` on are `S`, those from `a + 100` on are `S'`. -/
noncomputable def srtOk (a : Nat) (S' S : List (Nat × Nat)) : Bool := pairsEq (((rawLit.drop a).take 100).foldr insertK S') S

theorem srt_step {a b : Nat} {S' S : List (Nat × Nat)} (h : sortK (rawLit.drop b) = S') (hc : srtOk a S' S = true)
    (hb : a + 100 = b) : sortK (rawLit.drop a) = S := by
  subst hb
  rw [← pairsEq_eq hc, ← h, ← sortK_append]
  congr 1
  rw [← List.drop_drop]
  exact (List.take_append_drop _ _).symm

-- `srtL_k` is the sorted list from the index `100 k` on
run_cmd do
  let raw := rawRun
  let n := (raw.length + 99) / 100
  let q (k : Nat) : TSyntax `term := quote k
  liftTermElabM do declare (Name.mkSimple s!"srtL_{n}") (mkApp (mkConst ``List [0]) natPairT) (pairsE [])
  let mut S : List (Nat × Nat) := []
  for k in (List.range n).reverse do
    S := ((raw.drop (100 * k)).take 100).foldr insertK S
    let s1 := Name.mkSimple s!"srtL_{k}"
    let s2 := Name.mkSimple s!"srtL_{k + 1}"
    let S' := S
    liftTermElabM do
      declare s1 (mkApp (mkConst ``List [0]) natPairT) (pairsE S')
      kernelTrue (`Wave0.Cert ++ Name.mkSimple s!"srt_{k}")
        (← elabBool (← `(srtOk $(q (100 * k)) $(mkIdent s2) $(mkIdent s1))))
  liftTermElabM do
    kernelTrue `Wave0.Cert.srt_end (← elabBool (← `(Nat.ble rawLit.length $(q (100 * n)))))
    kernelTrue `Wave0.Cert.srt_chain (← elabBool (← `(chainK $(mkIdent `srtL_0))))
  let mut pf ← `($(mkIdent `srt_nil))
  for k in (List.range n).reverse do
    pf ← `(srt_step (a := $(q (100 * k))) $pf $(mkIdent (Name.mkSimple s!"srt_{k}")) rfl)
  elabCommand (← `(theorem $(mkIdent `srt_nil) : sortK (rawLit.drop $(q (100 * n))) = $(mkIdent (Name.mkSimple s!"srtL_{n}")) := by
    rw [List.drop_eq_nil_of_le (Nat.ble_eq.mp $(mkIdent `srt_end))]
    rfl))
  elabCommand (← `(theorem $(mkIdent `srt_all) : sortK (rawLit.drop 0) = $(mkIdent `srtL_0) := $pf))

theorem raw_chain : chainK (sortK ((lay0.rawSections pinnedSpec).map keyOf)) = true := by
  rw [raw_lit]
  have h : sortK rawLit = srtL_0 := srt_all
  rw [h]
  exact srt_chain

#print axioms raw_chain

end

end Wave0.Cert
