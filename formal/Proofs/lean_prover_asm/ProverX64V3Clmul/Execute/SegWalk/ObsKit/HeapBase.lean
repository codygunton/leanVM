module

public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Bits
public import ProverX64V3Clmul.Execute.SegWalk.RunCallees
public import ProverX64V3Clmul.Execute.SegWalk.Ranges
public import ProverAsm.Model.Segments.Frame
public import ProverAsm.Model.Segments.Preserve
import ProverX64V3Clmul.Execute.SegWalk.GLog.Model
import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Observe

/-!
# A bit or limb hint's bits' base through `heap_base` (x86-64)

- `heapBase_leaf`: a call of `heap_base::<Segment>` (`HeapBaseSpec`) from a cut of a piece over
  the frame, the segment and more regions (`seg_callWS`), writing its 72-byte result at
  `192(%rsp)`; at the cut after it, `PHB`: the model's `heapBaseS` result, its machine stepped
  from the entry, the result's tag and base (ghost `27`) the low and high halves of the
  word at `192(%rsp)`;
- `heapBase_own`, `heapBase_rows`: `heapBaseS` keeps the own ranges and the rows;
- `word_high`: the high half of a word in memory.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.ObsKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH frameBytes frame_byte frame_sub
  toNat_ofNat_lt sub8_add word_of_wordAt)
open ProverX64V3Clmul.Execute.SegWalk.PutKit
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (limCall apart_sub)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (heapBaseS)

@[expose] public section

/-- `heap_base`'s result, memory results: its tag (ghost `27`), its base (ghost `47`). -/
def resHB : List (Nat × Nat × Nat) := [(0, 200, 27), (0, 204, 47)]

/-- `heap_base`'s ranges: its result at `192(%rsp)`, the segment. -/
def climHB : List (Nat × Nat × Nat) := [(0, 200, 272), (1, 0, 272)]

/-- **After `heap_base`** of `cell` on the machine `s'`: on `Ok (b, s'')` the machine stepped to
`s''`, the tag `u32::MAX` and the base `b` (the word at `192(%rsp)`, ghost `27`, and the one at
`196`, ghost `47`); on a fault some machine with `s'`'s rows and own
ranges, the tag `NotInK` (`2`) or `NotAGPower` (`3`). -/
def PHB [Kraken.Labels] (X : PCtx) (fr : List (Nat × Nat)) (s' : SegMem GPow) (cell : Nat)
    (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  match heapBaseS (M := SegMem GPow) cell s' with
  | .ok (b, s'') => PF X fr s'' (fun _ ↦ True) g m ∧ (g 27).toNat % 2 ^ 32 = 2 ^ 32 - 1 ∧
      (g 27).toNat / 2 ^ 32 = b ∧ (g 47).toNat % 2 ^ 32 = b
  | .error _ => ∃ s'' : SegMem GPow, s''.seg.rows = s'.seg.rows ∧ s''.seg.own = s'.seg.own ∧
      PF X fr s'' (fun _ ↦ True) g m ∧ ∃ t, (g 27).toNat % 2 ^ 32 = t ∧ (t = 2 ∨ t = 3)

end

public section

/-- **`heapBaseS` keeps the own ranges.** -/
theorem heapBase_own {cell b : Nat} {s' s'' : SegMem GPow}
    (h : heapBaseS (M := SegMem GPow) cell s' = .ok (b, s'')) : s''.seg.own = s'.seg.own :=
  (ProverAsm.Model.Execute.heapBaseS_pres (ProverAsm.Model.Segments.SegMem.grows_preserves s') cell s' b
    s'' (ProverAsm.Model.Segments.SegMem.Grows.refl s') h).1

/-- `heapBaseS` keeps the segment's ranges. -/
theorem heapBase_ranges {cell b : Nat} {s' s'' : SegMem GPow}
    (h : heapBaseS (M := SegMem GPow) cell s' = .ok (b, s'')) : SegMem.SameRanges s' s'' :=
  ProverAsm.Model.Execute.heapBaseS_pres (SegMem.ranges_preserves s') cell s' b s'' (SegMem.SameRanges.refl s') h

/-- `heap_base`'s ghosts beside its results are the leaf's. -/
theorem gC_hb [Kraken.Labels] {σ : List (Nat × Sym)} {E : Env} {d : MachineData} {j : Nat} (h27 : j ≠ 27)
    (h47 : j ≠ 47) (hσ : σ.lookup j = none) : gC σ [] resHB E d j = E.vars j := by
  have e27 : (27 == j) = false := beq_false_of_ne fun h ↦ h27 h.symm
  have e47 : (47 == j) = false := beq_false_of_ne fun h ↦ h47 h.symm
  simp only [gC, List.find?_nil, resHB, List.find?_cons, e27, e47, sv, hσ, Option.getD_none]
  rfl

/-! ## `heap_base` -/

/-- **`heapBaseS` keeps the rows**: `observe`'s machine and `g_log_below`'s keep them. -/
theorem heapBase_rows {cell b : Nat} {s' s'' : SegMem GPow}
    (h : heapBaseS (M := SegMem GPow) cell s' = .ok (b, s'')) : s''.seg.rows = s'.seg.rows := by
  let P : SegMem GPow → Prop := fun s ↦ s.seg.rows = s'.seg.rows
  have hget : ∀ c, ProverAsm.Model.Execute.PresS P (ProverAsm.Model.Execute.Machine.getS c) :=
    fun c m a m' hm hx ↦ by
      have e : m' = (ProverAsm.Model.Execute.Machine.get m c).2 :=
        (congrArg Prod.snd (Except.ok.inj hx)).symm
      rw [e, get_seg]
      exact (Arith.Back.keeps_observe m c).rows.trans hm
  have hlog : ∀ x bd f, ProverAsm.Model.Execute.PresS P
      (ProverAsm.Model.Execute.Machine.gLogOrS x bd f) := fun x bd f m a m' hm hx ↦ by
    have hr : (m.gLogBelow x bd).2.seg.rows = m.seg.rows := gLogBelow_rows m x bd
    rw [gLogOrS_seg, gLogE] at hx
    rcases hb : m.gLogBelow x bd with ⟨_ | k, m1⟩ <;> rw [hb] at hx hr
    · simp [gLogRes] at hx
    · simp only [gLogRes, Except.ok.injEq, Prod.mk.injEq] at hx
      obtain ⟨-, rfl⟩ := hx
      exact hr.trans hm
  refine (?_ : ProverAsm.Model.Execute.PresS P (heapBaseS cell)) s' b s'' rfl h
  unfold heapBaseS
  repeat' first
    | with_reducible exact ProverAsm.Model.Execute.PresS.lift _
    | with_reducible exact hget _
    | with_reducible exact hlog _ _ _
    | with_reducible refine ProverAsm.Model.Execute.PresS.bind ?_ fun _ ↦ ?_

/-- **The high half of a word** whose bytes from the fourth hold `x`. -/
theorem word_high {d : DataMem} {a : BitVec 64} {x : Nat}
    (h8 : ∀ i < 8, (d.get? (a + BitVec.ofNat 64 i)).isSome) (h : WordAt d (a + 4#64) 4 x) :
    (word d a).toNat / 2 ^ 32 = x := by
  have h8' : WordAt d a 8 (wordOf d a 8) := ⟨h8, rfl⟩
  have hlt := FrameAddress.wordAt_lt h8'
  rw [word_of_wordAt h8', toNat_ofNat_lt (lt_of_lt_of_le hlt (by decide)), ← h.2]
  have e : ∀ (a' : BitVec 64) n, wordOf d a' (n + 1) =
      wordOf d a' n + ((d.get? (a' + BitVec.ofNat 64 n)).getD 0).toNat * 256 ^ n := fun a' n ↦ by
    simp only [wordOf, List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton]
  have hs : ∀ i, d.get? (a + 4#64 + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 (4 + i)) :=
    fun i ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have h4 := FrameAddress.wordAt_lt
    (⟨fun i hi ↦ h8 i (by omega), rfl⟩ : WordAt d a 4 (wordOf d a 4))
  show wordOf d a (4 + 1 + 1 + 1 + 1) / 2 ^ 32 = wordOf d (a + 4#64) (0 + 1 + 1 + 1 + 1)
  rw [e a (4 + 1 + 1 + 1), e a (4 + 1 + 1), e a (4 + 1), e a 4, e (a + 4#64) (0 + 1 + 1 + 1),
    e (a + 4#64) (0 + 1 + 1), e (a + 4#64) (0 + 1), e (a + 4#64) 0]
  rw [show wordOf d (a + 4#64) 0 = 0 by simp [wordOf]]
  simp only [hs, Nat.reduceAdd, Nat.reducePow] at h4 ⊢
  omega

variable [Host] {X : PCtx} {fr : List (Nat × Nat)} {k : Nat} {os : List Nat}

/-- **A frame range as a callee's output** (`SegOutOk`): the `n` bytes at region 0's offset `j`
(from `R + (j - 8)`), at a call leaf `d1` (RSP `R - 8`, memory kept from the entry) of a cut
whose machine stepped from the piece's entry in `σ2`, `h2`, `tb2`. -/
theorem frame_segOut (H : HFrame X.d) {σ2 : RtState} {h2 : SegHdrs} {s' : SegMem GPow}
    {tb2 : Option GPowHdr} {d d1 : MachineData}
    (hs : SegStep X.d.rt (X.d.S + 8) X.d.σ X.d.sa X.d.h X.d.s X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh
      X.d.tb (WP X fr) σ2 h2 s' tb2 X.d.m0 d)
    (hk : Kept X.d.m0.dmem d1.dmem) (hr1 : rspOf d1 = X.d.R - 8#64)
    {j n : Nat} (hj : 8 ≤ j) (hn : j + n ≤ frameRegBytes) (h0 : 0 < n) :
    SegOutOk σ2 d1 X.d.S X.d.sa X.d.ga X.d.pgt X.d.n X.d.pg h2 X.d.gh s'.mem.g tb2
      (X.d.R + BitVec.ofNat 64 (j - 8)) n := by
  obtain ⟨nw, e, hin⟩ := frame_sub H hj hn h0
  have hF := (FrameOk.of_step H.on H.frame H.lookupsOff hs).1
  have hT1 := H.on.rt.1.1
  rw [H.rsp] at hT1
  have hnwF : NoWrap (frameReg X.d.R).1 (frameReg X.d.R).2 := H.frame.noWrap
  have e8 : (X.d.R - 8#64).toNat = X.d.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  have e2 : (X.d.R - 8#64 - BitVec.ofNat 64 X.d.S).toNat = X.d.R.toNat - 8 - X.d.S := by
    rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by rw [e8]; omega), e8]
  have hsub : ∀ {Y : BitVec 64} {m : Nat}, Apart (frameReg X.d.R).1 (frameReg X.d.R).2 Y m →
      Apart (X.d.R + BitVec.ofNat 64 (j - 8)) n Y m := fun {Y m} h ↦ by
    unfold Apart at h ⊢
    simp only [frameReg, frameRegBytes, NoWrap] at h hnwF hn
    rw [e8] at h
    rw [e]
    omega
  refine ⟨⟨fun i hi ↦ hk _ (frame_byte H (hin _ (inRange_off0 hi))).1, nw,
    fun p ⟨r, hr, hp⟩ ho ↦ ?_, fun l hl i hi hp ↦ H.frame.got l hl i hi (hin _ hp), ?_⟩,
    fun r hr ↦ hsub (hF.seg r hr), fun r hr ↦ ?_, fun c hc ↦ hsub (hF.empty c hc)⟩
  · rw [List.mem_singleton.1 hr] at hp
    exact frame_not_own H hs (hin p hp) ho
  · rw [hr1]
    unfold Apart
    right
    rw [e2, e]
    omega
  · rw [List.mem_singleton.1 hr]
    obtain ⟨h1, h2⟩ := hF.table _ List.mem_cons_self
    exact ⟨hsub h1, fun hb hb' b hb'' ↦ hsub (h2 hb hb' b hb'')⟩

/-- **The call of `heap_base` from a cut of a piece**: from `A` (the frame, the segment, then
`restA`, mapped at the entry; none born), the machine stepped to `s'` (`PF`), its cache sound, the call leaf `S`
writing only the return slot: RDI `192(%rsp)`, RSI the segment, EDX `cell` (`rdx`'s low half);
the piece writes `192(%rsp)`'s 72 bytes. At `B` (over the frame and the segment, `Shape`) after
the call with `PHB` and the leaf's own facts `R` of its ghosts, or a stop entry in the call. `hroom`: the lists of `s'` have room. -/
theorem heapBase_leaf {E : RunCfg} (hR : E.Ok) (hF : E.Full) (hI : HIn E X.d) (hHB : HeapBaseE E X.d.rt X.d.S) (H : LPre X fr os) {A B : Cut2}
    {restA : List (Nat × Nat)} (hArs : A.rs = rs ++ restA) (hAb : A.born = [])
    (hArsp : A.S.reg .rsp = some (.ptr 0 8)) (SB : Shape B [] os) (hBa : B.aliases = [])
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH A P g st) {s' : SegMem GPow} {Q : SegHdrs → Prop}
    (hP : PF X fr s' Q g st.data) (hso : s'.seg.own = X.d.s.seg.own) (hsr : SegMem.SameRanges X.d.s s') (hcs : CacheSound s') (hroom : Room E s' 1 1)
    (hmapA : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) →
      2 ≤ r → ∀ i < n, (X.d.m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome)
    (h192 : ∃ n, (192, n) ∈ fr ∧ faultBytes ≤ n)
    {S : SState} {σ : List (Nat × Sym)} (hσ : ∀ j, KeptG j → σ.lookup j = none)
    (hok : callOk2 σ [] resHB A B 2 S limCall climHB [] = true)
    (hlim : writesWithin S limCall = true)
    (hcov : (A.dirty ++ limCall ++ climHB).all (covered σ (exOf [] resHB) A B) = true)
    (hrsp : S.reg .rsp = some (.ptr 0 0)) (hrdi : S.reg .rdi = some (.ptr 0 200))
    (hrsi : S.reg .rsi = some (.ptr 1 0)) {e : Sym} (hrdx : S.reg .rdx = some e) {cell : Nat}
    (hcell : ((e.eval (A.envAt k g st.data)).setWidth 32).toNat = cell)
    {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call heapBaseLabel B.i))
    {R : (Nat → BitVec 64) → Prop} (hRg : ∀ d2, R (gC σ [] resHB (A.envAt k g st.data) d2)) :
    Eventually E.tr (fun st2 ↦ At2 k X.d.m0 8 (Out X.d) NoH B
      (fun g' m ↦ PHB X fr s' cell g' m ∧ R g')
      (gC σ [] resHB (A.envAt k g st.data) st2.data) st2 ∨ E.Stp st2) st1 := by
  obtain ⟨hg, hdf, hst⟩ := hP
  have HF := H.toHFrame
  have hT1 := HF.on.rt.1.1
  rw [HF.rsp] at hT1
  set V := A.envAt k g st.data with hV
  have hreg := regions_eq (k := k) (B := A) (rest := restA) hArs hg (d := st.data)
  have hb0 : V.base 0 = X.d.R - 8#64 := Env.base_eq (by rw [hreg]; rfl)
  have hb1 : V.base 1 = X.d.sa := Env.base_eq (by rw [hreg]; rfl)
  have hr0 : rspOf st.data = X.d.R := cut_rsp hArs hArsp hA hg
  have hr1 : rspOf st1.data = X.d.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    show V.base 0 + BitVec.ofInt 64 0 = _
    rw [hb0]
    exact BitVec.add_zero _
  have hrdi1 : reg st1.data .rdi = X.d.R + 192#64 := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hrdi]
    show V.base 0 + BitVec.ofInt 64 200 = _
    rw [hb0, show BitVec.ofInt 64 200 = BitVec.ofNat 64 200 from rfl, sub8_add _ 200 (by decide)]
  have hrsi1 : reg st1.data .rsi = X.d.sa := by
    show st1.data.regs.get64 .rsi = _
    rw [hm.regs .rsi _ hrsi]
    show V.base 1 + BitVec.ofInt 64 0 = _
    rw [hb1]
    exact BitVec.add_zero _
  have hcell1 : u32Arg st1.data .rdx = cell := by
    show ((st1.data.regs.get64 .rdx).setWidth 32).toNat = cell
    rw [hm.regs .rdx _ hrdx]
    exact hcell
  have hk01 : Kept X.d.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  -- The result's 72 bytes, and the words at `192(%rsp)` and `196`: frame bytes.
  have hfE := frame_sub HF (j := 200) (n := faultBytes) (by decide) (by decide) (by decide)
  have nwE : NoWrap (X.d.R + 192#64) faultBytes := hfE.1
  have eE : (X.d.R + 192#64).toNat = X.d.R.toNat - 8 + 200 := hfE.2.1
  have inE : ∀ p, InRange (X.d.R + 192#64) faultBytes p →
      InRange (frameReg X.d.R).1 (frameReg X.d.R).2 p := hfE.2.2
  have in8a : ∀ p, InRange (X.d.R + 192#64) 8 p →
      InRange (frameReg X.d.R).1 (frameReg X.d.R).2 p :=
    (frame_sub HF (j := 200) (n := 8) (by decide) (by decide) (by decide)).2.2
  have e8 : (X.d.R - 8#64).toNat = X.d.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  have hW' : ∀ p, InRange (X.d.R + 192#64) faultBytes p → WP X fr p := fun p hp ↦ by
    obtain ⟨n, hn, hle⟩ := h192
    refine .inr (.inr ⟨(192, n), hn, ?_⟩)
    show (p - (X.d.R + 192#64)).toNat < n
    have : (p - (X.d.R + 192#64)).toNat < faultBytes := hp
    omega
  have hgOk : ∀ j, KeptG j → j ≠ 27 ∧ j ≠ 47 := by
    rintro j (h | h)
    · simp only [keptGh, List.mem_cons, List.not_mem_nil, or_false] at h
      omega
    · omega
  have hg' : ∀ d2 : MachineData, Gh X (gC σ [] resHB V d2) := fun d2 ↦
    hg.of_eq (fun j hj ↦ gC_hb (hgOk j hj).1 (hgOk j hj).2 (hσ j hj)) H.ex
  have in8b : ∀ p, InRange (X.d.R + 196#64) 8 p →
      InRange (frameReg X.d.R).1 (frameReg X.d.R).2 p :=
    (frame_sub HF (j := 204) (n := 8) (by decide) (by decide) (by decide)).2.2
  have h8 : ∀ (d2 : MachineData), (∀ p, InRange (frameReg X.d.R).1 (frameReg X.d.R).2 p → (d2.dmem.get? p).isSome) → ∀ o, (o = 192 ∨ o = 196) →
      ∀ i < 8, (d2.dmem.get? (X.d.R + BitVec.ofNat 64 o + BitVec.ofNat 64 i)).isSome := by
    rintro d2 hk o (rfl | rfl) i hi
    · exact hk _ (in8a _ (inRange_off0 hi))
    · exact hk _ (in8b _ (inRange_off0 hi))
  have w47 : ∀ d2 : MachineData, gC σ [] resHB V d2 47 = word d2.dmem (X.d.R + 196#64) := by
    intro d2
    show word d2.dmem (V.base 0 + BitVec.ofNat 64 204) = _
    rw [hb0, sub8_add _ 204 (by decide)]
  have e196 : X.d.R + 192#64 + 4#64 = X.d.R + 196#64 := by rw [BitVec.add_assoc]; rfl
  have w27 : ∀ d2 : MachineData, gC σ [] resHB V d2 27 = word d2.dmem (X.d.R + 192#64) := by
    intro d2
    show word d2.dmem (V.base 0 + BitVec.ofNat 64 200) = _
    rw [hb0, sub8_add _ 200 (by decide)]
  refine (seg_callWS hF hI (B := B) (rest := []) HF H.frIn hArs hAb SB.rs H.osOk SB.bounds hA hg hdf
    hmapA hst hr0 hso hm hpc rfl hok hlim hcov hrsp (fun a ha ↦ ?_)
    (W' := InRange (X.d.R + 192#64) faultBytes) hW' (fun a ha ↦ ?_)
    (fun _ q hq ↦ by rw [hBa] at hq; cases hq)
    (Pc := fun σ2 h2 tb2 m ↦ ((SegCallPre X.d.rt X.d.S σ2 (reg m .rsi) h2 s' X.d.pg X.d.pgt X.d.ga
        X.d.n X.d.gh tb2 m ∧ SegOutOk σ2 m X.d.S (reg m .rsi) X.d.ga X.d.pgt X.d.n X.d.pg h2 X.d.gh
          s'.mem.g tb2 (reg m .rdi) faultBytes) ∧ SegIn E X.d.S (reg m .rsi) h2 s' X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh m ∧
          Owns E (InRange (reg m .rdi) faultBytes) ∧ CacheSound s' ∧ Room E s' 1 1) ∧
      reg m .rsi = X.d.sa ∧ u32Arg m .rdx = cell ∧ reg m .rdi = X.d.R + 192#64)
    (Qc := fun σ2 h2 tb2 m m' ↦
      let post (s'' : SegMem GPow) (ret : MachineData → Prop) :=
        SegCallPost X.d.rt X.d.S σ2 X.d.sa h2 s' X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh tb2 s''
          (InRange (X.d.R + 192#64) faultBytes) (fun _ ↦ ret) m m'
      match heapBaseS (M := SegMem GPow) cell s' with
      | .ok (b, s'') => post s'' fun m' ↦
          WordAt m'.dmem (X.d.R + 192#64) 4 (2 ^ 32 - 1) ∧
            WordAt m'.dmem (X.d.R + 192#64 + 4#64) 4 b
      | .error _ => ∃ s'' : SegMem GPow, s''.seg.rows = s'.seg.rows ∧
          s''.seg.own = s'.seg.own ∧
          post s'' fun m' ↦ ∃ t, WordAt m'.dmem (X.d.R + 192#64) 4 t ∧ (t = 2 ∨ t = 3))
    (P' := fun g' m ↦ PHB X fr s' cell g' m ∧ R g') ?_ ?_ ?_)
  · -- The segment's bytes: the call's range `(1, 0, 272)`.
    have hnwS : NoWrap X.d.sa segBytes := HF.on.held.disj.1 _ List.mem_cons_self
    obtain ⟨h1, h2⟩ := (ProverX64V3Clmul.Runtime.inRange_iff hnwS).1 ha
    obtain ⟨q, hq, rest⟩ := FrameAddress.inLim_of (E := V) (a := a) (r := 1) (lo := 0)
      (hi := 272) (b := X.d.sa) (sz := 272) (by rw [hreg]; rfl) (by omega)
      (by unfold segBytes at h2; omega)
    exact ⟨q, by rw [List.mem_singleton.1 hq]; simp [climHB], rest⟩
  · -- The result's bytes: the call's range `(0, 200, 272)`.
    rw [ProverX64V3Clmul.Runtime.inRange_iff nwE, eE] at ha
    simp only [faultBytes] at ha
    obtain ⟨q, hq, rest⟩ := FrameAddress.inLim_of (E := V) (a := a) (r := 0) (lo := 200)
      (hi := 272) (b := X.d.R - 8#64) (sz := 2808) (by rw [hreg]; rfl)
      (by rw [e8]; omega) (by rw [e8]; omega)
    exact ⟨q, by rw [List.mem_singleton.1 hq]; simp [climHB], rest⟩
  · -- `heap_base`'s contract, its arguments the leaf's.
    intro σ2 h2 tb2 m ⟨hpre, hrsim, hcellm, hrdim⟩
    have h := hHB σ2 h2 s' X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh tb2 m (by beta_reduce; exact hpre)
    refine h.monoR fun st hst ↦ hst.imp_left fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, ?_⟩
    dsimp only at h3
    rw [hrsim, hcellm, hrdim] at h3
    exact h3
  · -- The precondition: the result's 72 bytes in the frame, apart from the machine.
    intro σ2 h2 tb2 _ hs2 hpre _
    rw [hrsi1, hrdi1]
    exact ⟨⟨⟨hpre, frame_segOut (j := 200) HF hs2 hk01 hr1 (by decide) (by decide) (by decide)⟩,
      hI.segIn hr1 hso hsr.reads hs2.g hs2.empty, fun d q hq ↦ hR.stk d q (hI.frame q (inE q hq)), hcs, hroom⟩, rfl, hcell1, rfl⟩
  · -- After the call: the machine, the result's words.
    intro σ2 h2 tb2 d2 _ hq
    dsimp only at hq
    cases hres : heapBaseS (M := SegMem GPow) cell s' with
    | ok p =>
      obtain ⟨b, s''⟩ := p
      rw [hres] at hq
      refine ⟨s'', _, hq, fun σ3 h3 tb3 hs3 hret hdf2 ↦ ⟨hg' d2, SB.fresh, ?_, hRg d2⟩⟩
      have hk : ∀ p, InRange (frameReg X.d.R).1 (frameReg X.d.R).2 p → (d2.dmem.get? p).isSome := fun p hp ↦
        HF.frame.mapped_step HF.on.held.disj hs3 hp
      unfold PHB
      rw [hres]
      dsimp only
      refine ⟨⟨hg' d2, hdf2, σ3, h3, tb3, hs3, trivial⟩, ?_, ?_, ?_⟩
      · rw [w27]
        exact word_low (h8 d2 hk 192 (.inl rfl)) hret.1
      · rw [w27]
        exact word_high (h8 d2 hk 192 (.inl rfl)) hret.2
      · rw [w47]
        exact word_low (h8 d2 hk 196 (.inr rfl)) (by rw [← e196]; exact hret.2)
    | error f =>
      rw [hres] at hq
      obtain ⟨s'', hrows, hown, hpost⟩ := hq
      refine ⟨s'', _, hpost, fun σ3 h3 tb3 hs3 hret hdf2 ↦ ⟨hg' d2, SB.fresh, ?_, hRg d2⟩⟩
      have hk : ∀ p, InRange (frameReg X.d.R).1 (frameReg X.d.R).2 p → (d2.dmem.get? p).isSome := fun p hp ↦
        HF.frame.mapped_step HF.on.held.disj hs3 hp
      unfold PHB
      rw [hres]
      dsimp only
      obtain ⟨t, ht, ht23⟩ := hret
      exact ⟨s'', hrows, hown, ⟨hg' d2, hdf2, σ3, h3, tb3, hs3, trivial⟩, t,
        by rw [w27]; exact word_low (h8 d2 hk 192 (.inl rfl)) ht, ht23⟩

end

end ProverX64V3Clmul.Execute.SegWalk.ObsKit
