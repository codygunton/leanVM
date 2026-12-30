module

public import ProverX64V3Clmul.Shim.StartK.FGKitG
public import ProverX64V3Clmul.Shim.StartK.FGChecks

/-!
# `start`'s phase G: its start (`vwOp`)

The witness's `vec_with` returned (`PVwOp`): `ALLOC_FAILED` to `errMap`; the witness's empty
`Vec` copied to `240(%rsp)` (the 12-byte copy at `28(%rsp)`, `copy12_of_match`), then no stream
record (`tail`) or the first (`streams`, the record a new read-only region).

- `FCore.edge0`: `FCore` after a leaf that writes the frame off the map's header, any map;
- `wBlocks_zero`: an empty witness's blocks, its buffer's;
- `gcore_of_vwOp`: phase G's facts from phase F's and the empty witness;
- `vwOp_errMap`, `vwOp_tail`, `vwOp_streams`: the three leaves.
-/

namespace ProverX64V3Clmul.Shim.StartK

set_option linter.unusedSectionVars false

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End ProverAsm.Model.End.Repr ProverAsm.Model.Shim ProverAsm.Model.Execute
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)
open LeanVM.Parameters (E)

@[expose] public section

/-- An empty witness's blocks: its buffer's. -/
theorem wBlocks_zero (d : DataMem) (p cap : Nat) : wBlocks d p 0 cap = vecBlock 48 cap p := by
  simp [wBlocks, elemsBlocks]

/-- An edge's ghost below `n`, its substitution's ghosts all from `n`. -/
theorem gOf_below [Kraken.Labels] {σ : List (Nat × Sym)} {n : Nat}
    (hσ : σ.all (fun q ↦ decide (n ≤ q.1)) = true) {env : Env} {g : Nat → BitVec 64}
    (henv : env.vars = g) {j : Nat} (hj : j < n) : gOf σ env j = g j := by
  rw [gOf_none (lookup_none fun q hq ↦ ?_), henv]
  have := List.all_eq_true.mp hσ q hq
  simp only [decide_eq_true_eq] at this
  omega

/-- `x + (y << 4)` of an address and a count of 16-byte records. -/
theorem add_shl4 {x y : BitVec 64} {p n : Nat} (hx : x.toNat = p) (hy : y.toNat = n)
    (hn : n < 2 ^ 32) :
    BinOp.apply .add .W64 x (BinOp.apply .shl .W64 y (BitVec.ofNat 64 4)) =
      BitVec.ofNat 64 (p + 16 * n) := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 4) = 4 := by decide
  simp only [BinOp.apply, low_W64, ext_W64, hs]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, hx, hy, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  have h16 : n * 2 ^ 4 = 16 * n := by ring
  rw [h16]
  generalize hN : (2 : Nat) ^ 64 = N
  have hN' : 16 * n < N := by subst hN; omega
  rw [Nat.mod_eq_of_lt hN']

section
variable [Host] {c : SC}

/-- **Byte `t` of stream record `k`**: the input's, data memory at the entry. -/
theorem srec_byte (h : SHyp c) {k t : Nat} (hk : k < c.A.streams.length) (ht : t < 16) :
    c.R (BitVec.ofNat 64 (c.pS + 16 * k) + BitVec.ofNat 64 t) ∧
      (c.m0.dmem.get? (BitVec.ofNat 64 (c.pS + 16 * k) + BitVec.ofNat 64 t)).isSome := by
  obtain ⟨hb, -, -⟩ := srec_word h hk (t := t / 8) (by omega)
  have he : BitVec.ofNat 64 (c.pS + 16 * k + 8 * (t / 8)) + BitVec.ofNat 64 (t % 8) =
      BitVec.ofNat 64 (c.pS + 16 * k) + BitVec.ofNat 64 t := by
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 1
    omega
  rw [← he]
  exact hb (t % 8) (by omega)

/-- **`FCore` after a leaf** whose writes are in the frame off the hint map's header, any map. -/
theorem FCore.edge0 (h : SHyp c) {A : Cut2} (hrs : A.rs.take 6 = baseRs) {g G : Nat → BitVec 64}
    {s s1 : MachineState} (hfx : Fixed c.m0 fsz g) {lim : List (Nat × Nat × Nat)}
    (hlim : limOk A lim = true) (h0 : ∀ q ∈ lim, q.1 = 0)
    (hmap : ∀ q ∈ lim, q.2.2 ≤ 616 ∨ 664 ≤ q.2.1) {names : List String} {prog : List Op}
    {m : List (Nat × List RHint)} {lists : Nat} {arms : List Nat} {more : List HeapBlock}
    (hF : FCore c G s.data names prog m lists arms more)
    (hsame : ∀ a, ¬ InLim (A.envAt c.k g s.data) lim a → s1.data.dmem.get? a = s.data.dmem.get? a)
    (hb1 : SBase c (nameOpBlocks G ++ hintsBlocks s.data.dmem c.mapA ++ more) s1.data) :
    FCore c G s1.data names prog m lists arms more ∧
      hintsBlocks s1.data.dmem c.mapA = hintsBlocks s.data.dmem c.mapA := by
  obtain ⟨-, ⟨σ, -, ht, -⟩, -, -, -⟩ := hF.base
  refine FCore.frame0 hF (ctrl_agree hF.base.2.2.2.2 hb1.2.2.2.2 hF.map.2.2)
    (fun b hb i hi ↦ hsame _ (fresh_not_lim h hrs hfx hlim
      ((ht.2 b (List.mem_append_left _ hb)).2.1 i hi))) (fun i hi ↦ ?_) hb1
  show s1.data.dmem.get? (c.base + BitVec.ofNat 64 (slot 608) + BitVec.ofNat 64 i) =
    s.data.dmem.get? (c.base + BitVec.ofNat 64 (slot 608) + BitVec.ofNat 64 i)
  rw [ProverAsm.Model.End.Repr.addr_add]
  exact hsame _ (frame_not_lim h hrs hfx h0 (by simp only [slot, fsz]; omega) fun q hq ↦ by
    rcases hmap q hq with h' | h' <;> simp only [slot] <;> omega)

end

/-- **Phase G's facts from phase F's** with the witness's empty `Vec` (capacity ghost `69`, buffer
`70`, length `71`) at ghosts `52` to `54`. -/
theorem gcore_of_vwOp [Kraken.Labels] {c : SC} {g g' : Nat → BitVec 64} {d : MachineData}
    {names : List String} {prog : List Op} {m : List (Nat × List RHint)} {lists : Nat}
    (hF : FCore c g d names prog m lists [] (vecBlock 48 (g 69).toNat (g 70).toNat))
    (h1 : ∀ j, 30 ≤ j → j < 36 → g' j = g j) (h52 : g' 52 = g 69) (h53 : g' 53 = g 70)
    (h54 : g' 54 = g 71) (h71 : g 71 = 0#64) (h70 : g 70 ≠ 0#64) (h70a : (g 70).toNat % 8 = 0)
    (hcap : 48 * (g 69).toNat < 2 ^ 63) (h69 : (g 69).toNat = c.A.streams.length) :
    GCore c g' d names prog m [] [] := by
  obtain ⟨hb, hN, hO, hS, ⟨hM, -, hcs⟩, -⟩ := hF
  have hw : wBlocks d.dmem (g' 53).toNat (g' 54).toNat (g' 52).toNat =
      vecBlock 48 (g 69).toNat (g 70).toNat := by
    rw [h52, h53, h54, h71]
    exact wBlocks_zero _ _ _
  refine ⟨?_, ?_, ?_, hM, ?_, hcs, ?_⟩
  · rw [nameOpBlocks_eq (h1 30 (by decide) (by decide)) (h1 31 (by decide) (by decide))
      (h1 33 (by decide) (by decide)) (h1 34 (by decide) (by decide)), hw, List.append_nil]
    exact hb
  · unfold NamesVec at hN ⊢
    rw [h1 30 (by decide) (by decide), h1 31 (by decide) (by decide), h1 32 (by decide) (by decide)]
    exact hN
  · unfold OpsVec at hO ⊢
    rw [h1 33 (by decide) (by decide), h1 34 (by decide) (by decide), h1 35 (by decide) (by decide)]
    exact hO
  · have hp0 : (g 70).toNat ≠ 0 := fun h0 ↦ h70 (BitVec.eq_of_toNat_eq (by simpa using h0))
    have hlt := (g 70).isLt
    refine ⟨⟨?_, ?_, ?_, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩, ?_, ?_, ?_, fun i hi ↦ ?_⟩
    · rw [h53]; exact hp0
    · rw [h53]; exact h70a
    · rw [h53, List.length_nil, Nat.mul_zero, Nat.add_zero]; omega
    · rw [h54, h71]; rfl
    · rw [h54, h71]; exact Nat.zero_le _
    · rw [h52]
      generalize hN : (2 : Nat) ^ 63 = N at hcap ⊢
      omega
    · rw [h54, h71] at hi
      exact absurd hi (Nat.not_lt_zero _)
  · rw [h52]; exact h69

section
variable [Host] {c : SC}

/-- **`vwOp`'s `ALLOC_FAILED`**: the status `4` from the result's bytes, to `errMap`. -/
theorem vwOp_errMap (h : SHyp c) {g : Nat → BitVec 64} {s : MachineState}
    (hA : AtS c vwOp (PVwOp c) g s) {s1 : MachineState}
    (hm : Match (vwOp.envAt c.k g s.data) wVwOp.S0 s1.data)
    (hc : (SBool.cmp .eq .W64 (.var 69) (.lit 18446744073709551615)).eval
      (vwOp.envAt c.k g s.data) = true)
    (hpc : s1.pc = Host.addrOf (c.k + errMap.i)) :
    AtS c errMap (PErrMap c) (gOf σVwOp0_errMap (vwOp.envAt c.k g s.data)) s1 := by
  obtain ⟨o, names, prog, m, lists, hres⟩ := hA.p
  have henv : (vwOp.envAt c.k g s.data).vars = g := rfl
  have h69 : g 69 = BitVec.ofNat 64 18446744073709551615 := cond_eqT hc
  rcases hres with ⟨-, hby, hlead, hF⟩ | ⟨-, -, -, -, hcap, -⟩
  swap
  · have hx : (g 69).toNat = 18446744073709551615 := by rw [h69]; rfl
    rw [hx] at hcap
    exact absurd hcap (by decide)
  obtain ⟨hok, hlim, hcv⟩ := ckVwOp0_errMap
  refine edge_step h rfl hA hF.base hm hpc (B := errMap) (P' := PErrMap c) (σs := σVwOp0_errMap)
    (p := 6) (lim := []) hok hlim hcv (fresh2_none (by decide))
    (fun _ hq ↦ (List.not_mem_nil hq).elim) (fun _ hq ↦ (List.not_mem_nil hq).elim)
    fun hb1 hsame ↦ ?_
  have hdm := dmem_nil hsame
  have h70 : (g 70).toNat = ProverAsm.Runtime.wordOf s.data.dmem (c.base + BitVec.ofNat 64 32) 8 :=
    (frame_word (A := vwOp) rfl hA (X := 24) (j := 70) (by decide)).symm
  have hst : ProverAsm.Runtime.wordOf s.data.dmem (c.base + BitVec.ofNat 64 32) 8 % 2 ^ 32 = 4 := by
    refine status_alloc ?_
    rw [show c.base + BitVec.ofNat 64 32 = c.base + BitVec.ofNat 64 24 + 8#64 by
      simp only [ProverAsm.Model.End.Repr.addr_add]]
    exact hby
  refine ⟨o, allocFailed, hlead, ?_, by decide, ?_, ?_⟩
  · rw [gOf_some rfl]
    show (Sym.bytesOf (g 70) 0 4).toNat = 4
    rw [bytesOf04, h70, hst]
  · rw [nameOpBlocks_gOf henv rfl rfl rfl rfl, hdm]
    simpa only [List.append_nil] using hb1
  · rw [hdm]
    exact hF.map.tableOk

/-- The words `tailOp` lacks: the witness's pointer and length. -/
theorem tail_copyWords : ∀ w ∈ tail.words, w ∉ tailOp.words →
    w = slotW 248 (.var 53) ∨ w = slotW 256 (.var 54) := by
  decide

/-- The words `streamsOp` lacks: the witness's pointer and length. -/
theorem streams_copyWords : ∀ w ∈ streams.words, w ∉ streamsOp.words →
    w = slotW 248 (.var 53) ∨ w = slotW 256 (.var 54) := by
  decide

/-- **No stream record**: the witness's empty `Vec`, phase H's start `tail`. -/
theorem vwOp_tail (h : SHyp c) {g : Nat → BitVec 64} {s : MachineState}
    (hA : AtS c vwOp (PVwOp c) g s) {s1 : MachineState}
    (hm : Match (vwOp.envAt c.k g s.data) wVwOp.S1 s1.data)
    (hc0 : (SBool.cmp .eq .W64 (.var 37) (.lit 0)).eval (vwOp.envAt c.k g s.data) = true)
    (hc : (SBool.cmp .eq .W64 (.var 69) (.lit 18446744073709551615)).eval
      (vwOp.envAt c.k g s.data) = false)
    (hpc : s1.pc = Host.addrOf (c.k + tail.i)) :
    AtS c tail (PTail c) (gOf σVwOp1_tail (vwOp.envAt c.k g s.data)) s1 := by
  obtain ⟨o, names, prog, m, lists, hres⟩ := hA.p
  have henv : (vwOp.envAt c.k g s.data).vars = g := rfl
  have h69 : g 69 ≠ BitVec.ofNat 64 18446744073709551615 := cond_neF hc
  have h37 : g 37 = BitVec.ofNat 64 0 := cond_eqT hc0
  rcases hres with ⟨he, -⟩ | ⟨he69, h71, h70, h70a, hcap, hlead, hF⟩
  · exact absurd he h69
  have hlow : ∀ j, j < 52 → (gOf σVwOp1_tail (vwOp.envAt c.k g s.data)) j = g j := fun j hj ↦ gOf_below (n := 52) (by decide) henv hj
  have h52 : (gOf σVwOp1_tail (vwOp.envAt c.k g s.data)) 52 = g 69 := by rw [gOf_some rfl]; rfl
  have h53 : (gOf σVwOp1_tail (vwOp.envAt c.k g s.data)) 53 = g 70 := by rw [gOf_some rfl]; rfl
  have h54 : (gOf σVwOp1_tail (vwOp.envAt c.k g s.data)) 54 = g 71 := by rw [gOf_some rfl]; rfl
  have hS := hF.streams
  unfold StreamsW at hS
  simp only [lo_lt (show 36 < 60 by decide), lo_lt (show 37 < 60 by decide),
    lo_lt (show 38 < 60 by decide), lo_lt (show 39 < 60 by decide), lo_lt (show 40 < 60 by decide),
    lo_lt (show 41 < 60 by decide)] at hS
  obtain ⟨-, a37, -, a39, -, a41⟩ := hS
  have hnil : c.A.streams = [] := List.eq_nil_of_length_eq_zero (by rw [← a37, h37]; rfl)
  rw [hnil, streamsAt_nil, pure_bind] at hlead
  obtain ⟨hok, hlim, hcv⟩ := ckVwOp1_tail
  have hA4 := edge_step h rfl hA hF.base hm hpc (B := tailOp) (P' := PTail c) (σs := σVwOp1_tail)
    (p := 6) hok hlim hcv (fresh2_none (by decide))
    (fun _ hq ↦ (List.not_mem_nil hq).elim) (fun _ hq ↦ (List.not_mem_nil hq).elim)
    fun hb1 hsame ↦ ?_
  · -- The two words of the copy, from its bytes.
    have hb0 : (tailOp.envAt c.k (gOf σVwOp1_tail (vwOp.envAt c.k g s.data)) s1.data).base 0 = c.base :=
      Env.base_eq (base0 rfl hA4.fixed s1.data _)
    obtain ⟨hlo, hhi⟩ := copy12_of_match hm (base0 rfl hA.fixed s.data _) (by decide) cpVwOp1
    refine hA4.reshape (ws := tail.words) (al := tail.aliases) (fun w hw j hj ↦ ?_)
      (fun _ hq ↦ (List.not_mem_nil hq).elim) hA4.p
    by_cases hw4 : w ∈ tailOp.words
    · exact hA4.m.known w hw4 j hj
    · rcases tail_copyWords w hw hw4 with rfl | rfl
      · show s1.data.dmem.get? ((tailOp.envAt c.k _ s1.data).base 0 + BitVec.ofNat 64 (256 + j)) = _
        rw [hb0]
        exact hlo j hj
      · show s1.data.dmem.get? ((tailOp.envAt c.k _ s1.data).base 0 + BitVec.ofNat 64 (264 + j)) = _
        rw [hb0]
        exact hhi j hj
  · -- `tail`'s facts.
    obtain ⟨hF1, -⟩ := FCore.edge0 h rfl hA.fixed hlim (by decide) (by decide) hF hsame hb1
    have hG := gcore_of_vwOp (g := g) (FCore.congr (fun j _ hj ↦ (lo_lt (show j < 60 by omega)).symm) hF1)
      (fun j _ hj ↦ hlow j (by omega)) h52 h53 h54 h71 h70 h70a hcap (by rw [he69]; exact a37)
    refine ⟨o, prog, m, [], c.A.entries, c.ct.values, hlead, by
      simpa only [List.append_nil] using hG.base, hG.names.2.1, hG.names.2.2.2.1, hG.ops, hG.map,
      hG.wit, ?_, ?_⟩
    · rw [hlow 39 (by decide)]; exact a39
    · rw [hlow 41 (by decide), a41]
      exact (List.length_map _).symm


/-- **The first stream record**: the witness's empty `Vec`, the streams' loop's head `streams` at
record `0`, a new read-only region. -/
theorem vwOp_streams (h : SHyp c) {g : Nat → BitVec 64} {s : MachineState}
    (hA : AtS c vwOp (PVwOp c) g s) {s1 : MachineState}
    (hm : Match (vwOp.envAt c.k g s.data) wVwOp.S2 s1.data)
    (hc0 : (SBool.cmp .eq .W64 (.var 37) (.lit 0)).eval (vwOp.envAt c.k g s.data) = false)
    (hc : (SBool.cmp .eq .W64 (.var 69) (.lit 18446744073709551615)).eval
      (vwOp.envAt c.k g s.data) = false)
    (hpc : s1.pc = Host.addrOf (c.k + streams.i)) :
    AtS c streams (PStreams c) (gOf σVwOp2_streams (vwOp.envAt c.k g s.data)) s1 := by
  obtain ⟨o, names, prog, m, lists, hres⟩ := hA.p
  have henv : (vwOp.envAt c.k g s.data).vars = g := rfl
  have h69 : g 69 ≠ BitVec.ofNat 64 18446744073709551615 := cond_neF hc
  have h37 : g 37 ≠ BitVec.ofNat 64 0 := cond_neF hc0
  rcases hres with ⟨he, -⟩ | ⟨he69, h71, h70, h70a, hcap, hlead, hF⟩
  · exact absurd he h69
  have hlow : ∀ j, j < 52 → gOf σVwOp2_streams (vwOp.envAt c.k g s.data) j = g j :=
    fun j hj ↦ gOf_below (n := 52) (by decide) henv hj
  have h52 : gOf σVwOp2_streams (vwOp.envAt c.k g s.data) 52 = g 69 := by rw [gOf_some rfl]; rfl
  have h53 : gOf σVwOp2_streams (vwOp.envAt c.k g s.data) 53 = g 70 := by rw [gOf_some rfl]; rfl
  have h54 : gOf σVwOp2_streams (vwOp.envAt c.k g s.data) 54 = g 71 := by rw [gOf_some rfl]; rfl
  have hS := hF.streams
  unfold StreamsW at hS
  simp only [lo_lt (show 36 < 60 by decide), lo_lt (show 37 < 60 by decide),
    lo_lt (show 38 < 60 by decide), lo_lt (show 39 < 60 by decide), lo_lt (show 40 < 60 by decide),
    lo_lt (show 41 < 60 by decide)] at hS
  obtain ⟨a36, a37, a38, a39, a40, a41⟩ := hS
  have hne : c.A.streams.length ≠ 0 := fun h0 ↦ h37 (BitVec.eq_of_toNat_eq (by rw [a37, h0]; rfl))
  have hpos : 0 < c.A.streams.length := Nat.pos_of_ne_zero hne
  have hlen32 : c.A.streams.length < 2 ^ 32 := (area_ok h (j := 5) (by decide)).1
  have hend := (srec_word h hpos (t := 0) (by decide)).2.2
  have a36' : (g 36).toNat = c.pS := by rw [a36]; unfold areaPtr; rw [ite_eq_right hne]
  have h84 : gOf σVwOp2_streams (vwOp.envAt c.k g s.data) 84 = BitVec.ofNat 64 (c.pS + 16 * 0) := by
    rw [gOf_some rfl]
    show g 36 = _
    apply BitVec.eq_of_toNat_eq
    rw [a36', BitVec.toNat_ofNat, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
  have h85 : gOf σVwOp2_streams (vwOp.envAt c.k g s.data) 85 =
      BitVec.ofNat 64 (c.pS + 16 * c.A.streams.length) := by
    rw [gOf_some rfl]
    exact add_shl4 a36' a37 hlen32
  have hk1 : KeptRel (rtRel c.σ₀.own) c.m0.dmem s1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hal6 : ∀ d : MachineData, ∀ q ∈ streamsOp.aliases,
      q.1.eval (streamsOp.envAt c.k (gOf σVwOp2_streams (vwOp.envAt c.k g s.data)) d) =
        (streamsOp.envAt c.k (gOf σVwOp2_streams (vwOp.envAt c.k g s.data)) d).base q.2.1 +
          BitVec.ofInt 64 q.2.2 := fun d q hq ↦ by
    simp only [streamsOp, dropW, streams, mk, List.mem_singleton] at hq
    subst hq
    show gOf σVwOp2_streams (vwOp.envAt c.k g s.data) 84 =
      (streamsOp.envAt c.k (gOf σVwOp2_streams (vwOp.envAt c.k g s.data)) d).base 6 +
        BitVec.ofInt 64 0
    rw [Env.base_eq (n := 16) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨hok, hlim, hcv⟩ := ckVwOp2_streams
  have hA4 := edge_step h rfl hA hF.base hm hpc (B := streamsOp) (P' := PStreams c)
    (σs := σVwOp2_streams) (p := 6) hok hlim hcv
    (area_fresh6 h (j := 84) (n := 16) rfl rfl rfl
      (by rw [hlow 17 (by decide)]; exact hA.fixed.base_eq)
      (by rw [hlow 5 (by decide)]; exact hA.fixed.regs .rdi)
      (by rw [hlow 3 (by decide)]; exact hA.fixed.regs .rdx) hk1 (by decide)
      (by unfold NoWrap; rw [h84, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
      fun t ht ↦ by rw [h84]; exact srec_byte h hpos ht)
    (hal6 s1.data) (fun q hq ↦ by simp [streamsOp, dropW, streams, mk] at hq)
    fun hb1 hsame ↦ ?_
  · -- The two words of the copy, from its bytes.
    have hb0 : (streamsOp.envAt c.k (gOf σVwOp2_streams (vwOp.envAt c.k g s.data)) s1.data).base 0 =
        c.base := Env.base_eq (base0 rfl hA4.fixed s1.data _)
    obtain ⟨hlo, hhi⟩ := copy12_of_match hm (base0 rfl hA.fixed s.data _) (by decide) cpVwOp2
    refine hA4.reshape (ws := streams.words) (al := streams.aliases) (fun w hw j hj ↦ ?_)
      (hal6 s1.data) hA4.p
    by_cases hw4 : w ∈ streamsOp.words
    · exact hA4.m.known w hw4 j hj
    · rcases streams_copyWords w hw hw4 with rfl | rfl
      · show s1.data.dmem.get? ((streamsOp.envAt c.k _ s1.data).base 0 + BitVec.ofNat 64 (256 + j)) = _
        rw [hb0]
        exact hlo j hj
      · show s1.data.dmem.get? ((streamsOp.envAt c.k _ s1.data).base 0 + BitVec.ofNat 64 (264 + j)) = _
        rw [hb0]
        exact hhi j hj
  · -- `streams`' facts.
    obtain ⟨hF1, -⟩ := FCore.edge0 h rfl hA.fixed hlim (by decide) (by decide) hF hsame hb1
    have hG := gcore_of_vwOp (g := g) (FCore.congr (fun j _ hj ↦ (lo_lt (show j < 60 by omega)).symm) hF1)
      (fun j _ hj ↦ hlow j (by omega)) h52 h53 h54 h71 h70 h70a hcap (by rw [he69]; exact a37)
    refine ⟨o, names, prog, m, [], 0, 0, 0, by simpa only [List.drop_zero] using hlead, rfl, hpos, h84,
      h85, ⟨Nat.zero_le _, Nat.zero_le _, ?_, ?_, ?_, ?_⟩, hG⟩
    · rw [hlow 39 (by decide), a39]; rfl
    · rw [hlow 38 (by decide), Nat.mul_zero, Nat.add_zero, ← a38, Nat.mod_eq_of_lt (g 38).isLt]
    · rw [hlow 41 (by decide), a41]; rfl
    · rw [hlow 40 (by decide), Nat.mul_zero, Nat.add_zero, ← a40, Nat.mod_eq_of_lt (g 40).isLt]

end

end

end ProverX64V3Clmul.Shim.StartK
