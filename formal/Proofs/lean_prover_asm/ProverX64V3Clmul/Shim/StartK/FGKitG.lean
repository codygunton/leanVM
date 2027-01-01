module

public import ProverX64V3Clmul.Shim.StartK.FGInvG
public import ProverX64V3Clmul.Shim.StartK.FGPush
public import ProverX64V3Clmul.Shim.StartK.Witness

/-!
# `start`'s phase G: what its leaves share

- `gOf_id`: an edge whose substitution keeps every ghost;
- `pairs_get`, `srec_word`, `ent_word`: the stream records' and the value counts' words;
- `WitVec.frameAgree`: the witness in memory that agrees on its blocks, its blocks read alike;
- `GCore.frame`, `GCore.congr`: phase G's facts in other memory, over other ghosts;
- `GFail.frame`: a failure's facts after a call that keeps the blocks but `more`;
- `errWit_of_gfail`: **the failures' shared lemma**, `GFail` with no block besides the witness's
  at `errWit` gives `PErrWit` (`wBlocks_free`, `wBlocks_reads`).
-/

namespace ProverX64V3Clmul.Shim.StartK

set_option linter.unusedSectionVars false

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End ProverAsm.Model.End.Repr ProverAsm.Model.Shim ProverAsm.Model.Execute
open LeanVM.Parameters (E)

@[expose] public section

/-! ## Ghosts -/

/-- **An edge that keeps every ghost**: each substitution `j ↦ var j`. -/
theorem gOf_id [Kraken.Labels] {σ : List (Nat × Sym)}
    (hσ : σ.all (fun q ↦ decide (q.2 = .var q.1)) = true) {env : Env} {g : Nat → BitVec 64}
    (henv : env.vars = g) : gOf σ env = g := by
  funext j
  show (sv σ j).eval env = g j
  unfold sv
  cases hl : σ.lookup j with
  | none => rw [← henv]; rfl
  | some x =>
    have hq := List.all_eq_true.mp hσ _ (lookup_mem hl)
    simp only [decide_eq_true_eq] at hq
    rw [hq, ← henv]
    rfl

/-! ## The areas' words -/

/-- The words of a list of pairs, two each. -/
theorem pairs_length (L : List (Nat × Nat)) : (L.flatMap fun r ↦ [r.1, r.2]).length = 2 * L.length := by
  induction L with
  | nil => rfl
  | cons r L ih =>
    simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_nil]
    omega

theorem pairs_get (L : List (Nat × Nat)) {k t : Nat} (hk : k < L.length) (ht : t < 2) :
    (L.flatMap fun r ↦ [r.1, r.2]).getD (2 * k + t) 0 = if t = 0 then (L[k]!).1 else (L[k]!).2 := by
  induction L generalizing k with
  | nil => simp at hk
  | cons r L ih =>
    cases k with
    | zero =>
      interval_cases t <;> simp
    | succ k =>
      rw [List.flatMap_cons, show 2 * (k + 1) + t = (2 * k + t) + 2 by omega]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_sub_cancel]
      rw [← List.getD_eq_getElem?_getD, ih (by simpa using hk)]
      simp

section
variable [Host] {c : SC}

/-- **Word `t` of stream record `k`**: its bytes the input's, data memory at the entry; the name's
index (`t = 0`) or the value counts' count (`t = 1`); the records not wrapping. -/
theorem srec_word (h : SHyp c) {k t : Nat} (hk : k < c.A.streams.length) (ht : t < 2) :
    (∀ i < 8, c.R (BitVec.ofNat 64 (c.pS + 16 * k + 8 * t) + BitVec.ofNat 64 i) ∧
      (c.m0.dmem.get? (BitVec.ofNat 64 (c.pS + 16 * k + 8 * t) + BitVec.ofNat 64 i)).isSome) ∧
    wordOf c.m0.dmem (BitVec.ofNat 64 (c.pS + 16 * k + 8 * t)) 8 =
      (if t = 0 then (c.A.streams[k]!).1 else (c.A.streams[k]!).2) ∧
    c.pS + 16 * c.A.streams.length ≤ 2 ^ 64 := by
  have hlen := pairs_length c.A.streams
  have hw : WordArea c.R c.m0.dmem c.pS c.A.streams.length
      (c.A.streams.flatMap fun r ↦ [r.1, r.2]) := h.input.2.2.2.2.2.2.2.1
  obtain ⟨-, -, hb, hall⟩ := hw.2 (by omega)
  have hk' : 2 * k + t < (c.A.streams.flatMap fun r ↦ [r.1, r.2]).length := by rw [hlen]; omega
  have hwk := hall (2 * k + t) hk'
  have hpS : c.pS < 2 ^ 64 := hdr_lt h (i := 10) (by decide)
  have ha : at' (BitVec.ofNat 64 c.pS) (8 * (2 * k + t)) = BitVec.ofNat 64 (c.pS + 16 * k + 8 * t) := by
    rw [at', show c.pS + 16 * k + 8 * t = c.pS + 8 * (2 * k + t) by ring, BitVec.ofNat_add]
  rw [ha] at hwk
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpS] at hb
  refine ⟨fun i hi ↦ ?_, ?_, by omega⟩
  · have hbt := hwk.2.1 i (by simp [leBytes]; omega)
    have hR := hwk.2.2 i (by simp [leBytes]; omega)
    exact ⟨hR, by rw [hbt]; rfl⟩
  · rw [natAt_wordOf hwk, ← pairs_get c.A.streams hk ht, List.getD_eq_getElem _ _ hk']

/-- **Value count `i`**: its bytes the input's, data memory at the entry; the count; not
wrapping. -/
theorem ent_word (h : SHyp c) {i : Nat} (hi : i < c.A.entries.length) :
    (∀ t < 8, c.R (BitVec.ofNat 64 (c.pE + 8 * i) + BitVec.ofNat 64 t) ∧
      (c.m0.dmem.get? (BitVec.ofNat 64 (c.pE + 8 * i) + BitVec.ofNat 64 t)).isSome) ∧
    wordOf c.m0.dmem (BitVec.ofNat 64 (c.pE + 8 * i)) 8 = c.A.entries[i]! ∧
    c.pE + 8 * c.A.entries.length ≤ 2 ^ 64 := by
  have hw : WordArea c.R c.m0.dmem c.pE c.A.entries.length c.A.entries := h.input.2.2.2.2.2.2.2.2.1
  obtain ⟨-, -, hb, hall⟩ := hw.2 (by omega)
  have hwk := hall i hi
  have hpE : c.pE < 2 ^ 64 := hdr_lt h (i := 12) (by decide)
  have ha : at' (BitVec.ofNat 64 c.pE) (8 * i) = BitVec.ofNat 64 (c.pE + 8 * i) := by
    rw [at', BitVec.ofNat_add]
  rw [ha] at hwk
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpE] at hb
  refine ⟨fun t ht ↦ ?_, ?_, by omega⟩
  · have hbt := hwk.2.1 t (by simp [leBytes]; omega)
    have hR := hwk.2.2 t (by simp [leBytes]; omega)
    exact ⟨hR, by rw [hbt]; rfl⟩
  · rw [natAt_wordOf hwk, getElem!_pos c.A.entries i hi]

end

/-! ## The witness in other memory -/

section
variable {d d' : DataMem}

/-- An element's address, as `SliceAt` and `elemsBlocks` write it. -/
theorem elem_addr (p j : Nat) :
    BitVec.ofNat 64 (p + 48 * j) = BitVec.ofNat 64 p + BitVec.ofNat 64 (48 * j) := by
  rw [BitVec.ofNat_add]

/-- **The witness in memory that agrees on its blocks**: it holds the same elements, its blocks
read alike. -/
theorem WitVec.frameAgree {g : Nat → BitVec 64} {w : List (String × List (List E))}
    (h : WitVec d g w) (hag : Agree d d' (wBlocks d (g 53).toNat (g 54).toNat (g 52).toNat)) :
    WitVec d' g w ∧
      wBlocks d' (g 53).toNat (g 54).toNat (g 52).toNat = wBlocks d (g 53).toNat (g 54).toNat (g 52).toNat := by
  obtain ⟨⟨hp0, hpal, hbnd, hel⟩, hlen, hle, hcap, hsh⟩ := h
  set p := (g 53).toNat
  set n := (g 54).toNat
  set cap := (g 52).toNat
  -- The elements' 48 bytes, in the buffer.
  have h48 : ∀ j < n, AgreeAt d d' (BitVec.ofNat 64 p + BitVec.ofNat 64 (48 * j)) 48 := by
    intro j hj
    have hc : cap ≠ 0 := by omega
    have hmem : (BitVec.ofNat 64 p, 48 * cap) ∈ wBlocks d p n cap := by
      unfold wBlocks vecBlock
      simp [hc]
    exact fun i hi ↦ by rw [addr2]; exact hag _ hmem _ (by omega)
  have hblk : ∀ j < n, ∀ b ∈ elemBlocks d (BitVec.ofNat 64 p + BitVec.ofNat 64 (48 * j)),
      AgreeAt d d' b.1 b.2 := by
    intro j hj b hb i hi
    refine hag b ?_ i hi
    unfold wBlocks elemsBlocks
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, List.mem_range'.mpr ⟨j, hj, by omega⟩, hb⟩)
  have hw' : ∀ j (hj : j < w.length), shimRepr.witnessElem d'
      (BitVec.ofNat 64 (p + 48 * j)) w[j] := by
    intro j hj
    rw [elem_addr]
    have := hel j hj
    rw [elem_addr] at this
    exact shimRepr.witnessElem_frame this (h48 j (by omega)) (hblk j (by omega))
  have heb : ∀ j < n, elemBlocks d' (BitVec.ofNat 64 p + BitVec.ofNat 64 (48 * j)) =
      elemBlocks d (BitVec.ofNat 64 p + BitVec.ofNat 64 (48 * j)) := by
    intro j hj
    have := hel j (by omega)
    rw [elem_addr] at this
    exact elemBlocks_congr this fun b hb i hi ↦ by
      rcases List.mem_cons.mp hb with rfl | hb
      · exact h48 j hj i hi
      · exact hblk j hj b hb i hi
  have hbuf : vecBlock 48 cap p = vecBlock 48 cap p := rfl
  refine ⟨⟨⟨hp0, hpal, hbnd, hw'⟩, hlen, hle, hcap, fun j hj ↦ ?_⟩, ?_⟩
  · rw [(h48 j hj).field (k := 5) (by omega), (h48 j hj).field (k := 3) (by omega)]
    exact hsh j hj
  · unfold wBlocks elemsBlocks
    congr 1
    exact List.flatMap_congr fun j hj ↦ heb j (by have := List.mem_range'.mp hj; omega)

end

/-! ## Phase G's facts in other memory -/

section
variable [Host] {c : SC}

/-- **Phase G's facts over other ghosts** that agree on the names', the instructions' and the
witness's. -/
theorem GCore.congr {g g' : Nat → BitVec 64} {d : MachineData} {names : List String}
    {prog : List Op} {byPc : List (Nat × List RHint)} {w : List (String × List (List E))}
    {more : List HeapBlock} (h1 : ∀ j, 30 ≤ j → j < 36 → g' j = g j)
    (h2 : ∀ j, 52 ≤ j → j < 55 → g' j = g j) (hG : GCore c g d names prog byPc w more) :
    GCore c g' d names prog byPc w more := by
  obtain ⟨hb, hn, ho, hm, hw, hs, hc⟩ := hG
  have e : ∀ j, 30 ≤ j → j < 36 → g' j = g j := h1
  refine ⟨?_, ?_, ?_, hm, ?_, hs, by rw [h2 52 (by decide) (by decide)]; exact hc⟩
  · rw [nameOpBlocks_eq (e 30 (by decide) (by decide)) (e 31 (by decide) (by decide))
      (e 33 (by decide) (by decide)) (e 34 (by decide) (by decide)),
      h2 52 (by decide) (by decide), h2 53 (by decide) (by decide), h2 54 (by decide) (by decide)]
    exact hb
  · unfold NamesVec at hn ⊢
    rw [e 30 (by decide) (by decide), e 31 (by decide) (by decide), e 32 (by decide) (by decide)]
    exact hn
  · unfold OpsVec at ho ⊢
    rw [e 33 (by decide) (by decide), e 34 (by decide) (by decide), e 35 (by decide) (by decide)]
    exact ho
  · unfold WitVec at hw ⊢
    rw [h2 52 (by decide) (by decide), h2 53 (by decide) (by decide), h2 54 (by decide) (by decide)]
    exact hw

/-- **The names and the instructions in other memory** that agrees on their blocks and the
input's areas. -/
theorem namesOps_frame {g : Nat → BitVec 64} {d d' : MachineData} {names : List String}
    {prog : List Op} {todo todo' : List HeapBlock} (hb0 : SBase c todo d) (hb : SBase c todo' d')
    (hN : NamesVec c d.dmem g names) (hO : OpsVec d.dmem g prog)
    (hnb : ∀ b ∈ nameOpBlocks g, AgreeAt d.dmem d'.dmem b.1 b.2) :
    NamesVec c d'.dmem g names ∧ OpsVec d'.dmem g prog := by
  have hR : ∀ a, c.R a → (c.m0.dmem.get? a).isSome → d'.dmem.get? a = d.dmem.get? a :=
    fun a hr hm ↦ (hb.2.2.1 a hr hm).trans (hb0.2.2.1 a hr hm).symm
  refine ⟨?_, ?_⟩
  · obtain ⟨h32, h30, hle, hcap, hNA, hNR, hNB⟩ := hN
    have hsl : AgreeAt d.dmem d'.dmem (g 31) (16 * names.length) := by
      by_cases hc : (g 30).toNat = 0
      · have : names.length = 0 := by omega
        rw [this]
        exact fun i hi ↦ absurd hi (Nat.not_lt_zero _)
      · have hmem : (g 31, 16 * (g 30).toNat) ∈ nameOpBlocks g := by
          unfold nameOpBlocks vecBlock
          simp [hc]
        exact (hnb _ hmem).mono (by omega)
    have hf0 : ∀ j (hj : j < names.length),
        fieldOf d'.dmem (g 31 + BitVec.ofNat 64 (16 * j)) 0 =
          fieldOf d.dmem (g 31 + BitVec.ofNat 64 (16 * j)) 0 := fun j hj ↦
      (hsl.shift (o := 16 * j) (m := 16) (by omega)).field (by omega)
    refine ⟨h32, h30, hle, hcap, NamesAt.frame hNA hsl fun j hj i hi ↦ ?_, fun j hj i hi ↦ ?_, hNB⟩
    · have hx := hNR j hj i (by simpa [ByteArray.length_toList] using hi)
      exact hR _ hx.1 hx.2
    · rw [hf0 j hj]
      exact hNR j hj i hi
  · refine OpsVec.frame hO fun hc ↦ ?_
    have hmem : (BitVec.ofNat 64 (g 34).toNat, 48 * (g 33).toNat) ∈ nameOpBlocks g := by
      unfold nameOpBlocks vecBlock
      simp [hc]
    exact hnb _ hmem

/-- **Phase G's facts in other memory**: memory that agrees on the blocks `start` owns but `more`,
on the input's areas and on the hint map's header, `SBase` there with `more'`. -/
theorem GCore.frame {g : Nat → BitVec 64} {d d' : MachineData} {names : List String}
    {prog : List Op} {byPc : List (Nat × List RHint)} {w : List (String × List (List E))}
    {more more' : List HeapBlock} (hG : GCore c g d names prog byPc w more)
    (hblk : Agree d.dmem d'.dmem (nameOpBlocks g ++ hintsBlocks d.dmem c.mapA ++
      wBlocks d.dmem (g 53).toNat (g 54).toNat (g 52).toNat))
    (hhdr : AgreeAt d.dmem d'.dmem c.mapA 48)
    (hb : SBase c (nameOpBlocks g ++ hintsBlocks d.dmem c.mapA ++
      wBlocks d.dmem (g 53).toNat (g 54).toNat (g 52).toNat ++ more') d') :
    GCore c g d' names prog byPc w more' ∧
      hintsBlocks d'.dmem c.mapA = hintsBlocks d.dmem c.mapA ∧
      wBlocks d'.dmem (g 53).toNat (g 54).toNat (g 52).toNat =
        wBlocks d.dmem (g 53).toNat (g 54).toNat (g 52).toNat := by
  obtain ⟨hb0, hN, hO, hM, hW, hcs, hwc⟩ := hG
  have hstat := ctrl_agree hb0.2.2.2.2 hb.2.2.2.2 hcs
  obtain ⟨hM', hbeq⟩ := MapHolds.frame hM hhdr hstat
    (fun b hb i hi ↦ hblk b (List.mem_append_left _ (List.mem_append_right _ hb)) i hi)
  obtain ⟨hW', hweq⟩ := WitVec.frameAgree hW fun b hb i hi ↦ hblk b (List.mem_append_right _ hb) i hi
  obtain ⟨hN', hO'⟩ := namesOps_frame hb0 hb hN hO fun b hb i hi ↦
    hblk b (List.mem_append_left _ (List.mem_append_left _ hb)) i hi
  refine ⟨⟨by rw [hbeq, hweq]; exact hb, hN', hO', hM', hW', fun h0 ↦ ?_, hwc⟩, hbeq, hweq⟩
  rw [hhdr.field (k := 0) (by omega)]
  exact hcs (by rw [← hhdr.field (k := 1) (by omega)]; exact h0)

/-- **A failure's facts in other memory**: memory that agrees on the blocks `start` owns but
`more`, on the hint map's header, `SBase` there with `more'`. -/
theorem GFail.frame {g : Nat → BitVec 64} {d d' : MachineData} {more more' : List HeapBlock}
    (hF : GFail c g d more)
    (hblk : Agree d.dmem d'.dmem (hintsBlocks d.dmem c.mapA ++
      wBlocks d.dmem (g 53).toNat (g 54).toNat (g 52).toNat))
    (hhdr : AgreeAt d.dmem d'.dmem c.mapA 48)
    (hb : SBase c (nameOpBlocks g ++ hintsBlocks d.dmem c.mapA ++
      wBlocks d.dmem (g 53).toNat (g 54).toNat (g 52).toNat ++ more') d') :
    GFail c g d' more' := by
  obtain ⟨o, s, w, hlead, h29, hlt, -, hok, hW⟩ := hF
  obtain ⟨hHB, hok'⟩ := hints_congr (fun b hb i hi ↦ hblk b (List.mem_append_left _ hb) i hi)
    (fun _ hx ↦ hx) (fun k hk ↦ hhdr.field (by omega)) hok
  obtain ⟨hW', hweq⟩ := WitVec.frameAgree hW fun b hb i hi ↦ hblk b (List.mem_append_right _ hb) i hi
  exact ⟨o, s, w, hlead, h29, hlt, by rw [hHB, hweq]; exact hb, hok', hW'⟩

/-- The hint map's table well formed, from `MapHolds`. -/
theorem MapHolds.tableOk {d : DataMem} {a : BitVec 64} {byPc : List (Nat × List RHint)}
    (h : MapHolds c d a byPc) : HintsTableOk d a := by
  obtain ⟨_, _, _, _, _, hok, _⟩ := h
  exact hok

/-! ## The failures' shared lemma -/

/-- The witness's words at `errWit`: its capacity, pointer and length (ghosts `52` to `54`). -/
theorem errWit_fields {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {s : MachineState} (hA : AtS c errWit P g s) :
    fieldOf s.data.dmem c.witA 0 = (g 52).toNat ∧ fieldOf s.data.dmem c.witA 1 = (g 53).toNat ∧
      fieldOf s.data.dmem c.witA 2 = (g 54).toNat := by
  have e : ∀ k, fieldOf s.data.dmem c.witA k =
      fieldOf s.data.dmem (c.base + BitVec.ofNat 64 (slot (240 + 8 * k))) 0 := fun k ↦ by
    show fieldOf s.data.dmem (c.base + BitVec.ofNat 64 (slot 240)) k = _
    rw [fieldOf_frame]
    congr 3
    simp only [slot]
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [e 0]; exact frame_field (A := errWit) rfl hA (X := 240) (by decide) fun _ _ ↦ rfl
  · rw [e 1]; exact frame_field (A := errWit) rfl hA (X := 248) (by decide) fun _ _ ↦ rfl
  · rw [e 2]; exact frame_field (A := errWit) rfl hA (X := 256) (by decide) fun _ _ ↦ rfl

/-- **A failure in phase G at `errWit`**, no block besides the witness's to give back: `PErrWit`,
the witness's blocks (`wBlocks`) the ones its drop frees (`wBlocks_free`), covering what it reads
(`wBlocks_reads`). -/
theorem errWit_of_gfail {g : Nat → BitVec 64} {s : MachineState}
    (hA : AtS c errWit (fun g d ↦ GFail c g d []) g s) : AtS c errWit (PErrWit c) g s := by
  obtain ⟨o, sv, w, hlead, h29, hlt, hb, hok, hW⟩ := hA.p
  obtain ⟨f0, f1, f2⟩ := errWit_fields hA
  obtain ⟨-, hlen, hle, -, hsh⟩ := hW
  have hwok : WitnessVecOk s.data.dmem c.witA :=
    witnessVecOk_of (by rw [f0, f2]; exact hle) (by rw [f1, f2]; exact hsh)
  have hwb : wBlocks s.data.dmem (g 53).toNat (g 54).toNat (g 52).toNat =
      wBlocks s.data.dmem (fieldOf s.data.dmem c.witA 1) (fieldOf s.data.dmem c.witA 2)
        (fieldOf s.data.dmem c.witA 0) := by rw [f0, f1, f2]
  refine { hA with p := ⟨o, sv, wBlocks s.data.dmem (g 53).toNat (g 54).toNat (g 52).toNat, hlead,
    h29, hlt, by simpa only [List.append_nil] using hb, hok, hwok, ?_, ?_⟩ }
  · rw [hwb]; exact wBlocks_free _ _
  · rw [hwb]; exact wBlocks_reads hwok

end

end

end ProverX64V3Clmul.Shim.StartK
