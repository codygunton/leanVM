module

public import ProverX64V3Clmul.Ntt.Transform.WpWords
public import ProverX64V3Clmul.Ntt.Transform.GaPass
import all ProverX64V3Clmul.Ntt.Transform.GaWalks
import ProverAsm.Heavy

/-!
# `transform`: a pass whose source is in the window, from its head to its dispatch

- `Call.w461`: 461 to 602, the setup, for the tag `1` (`inP`) or `0`.
- `Call.w602`: 602 to the pool's path (619) or the inline path (722). A task takes one residue, so the task count is the
  step.
- `Call.w722`: 722 to the inline call (728).

The window's and `TOPOLOGY`'s words are read from regions that the code does not write (`at2_same`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs
open ProverAsm.Commit.X64.Keep (udiv32_nat)

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- **At the dispatch's head** (602) of a pass from the layer `s`: its layers (ghost `83`), step (`84`) and batch, one
residue (`85`, `86`), and its words. -/
structure Call.WGa (c : Call) (it : BitVec 64) (s : Nat) (inP : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends c.WAt it s (winSrc inP).tag g d where
  layers : (g 83).toNat = c.gAt s
  step : (g 84).toNat = c.stepAt s
  bit : (g 85).toNat % 256 = 0
  batch : g 86 = 1#64
  words : PassWords c.a.w (c.gpAt s) (winSrc inP) g

/-- **Past the dispatch's head**: the task count (ghost `87`) is the step. -/
structure Call.WGaN (c : Call) (it : BitVec 64) (s : Nat) (inP : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends c.WAt it s (winSrc inP).tag g d where
  layers : (g 83).toNat = c.gAt s
  step : (g 84).toNat = c.stepAt s
  batch : g 86 = 1#64
  count : (g 87).toNat = c.stepAt s
  words : PassWords c.a.w (c.gpAt s) (winSrc inP) g

/-- **On the inline path**: fewer than two tasks, or one thread. -/
def Call.WInl (c : Call) (it : BitVec 64) (s : Nat) (inP : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  c.WGaN it s inP g d ∧ (c.stepAt s < 2 ∨ c.T ≤ 1)

/-- **On the pool's path**: two tasks and two threads or more. -/
def Call.WPool (c : Call) (it : BitVec 64) (s : Nat) (inP : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  c.WGaN it s inP g d ∧ 2 ≤ c.stepAt s ∧ 2 ≤ c.T

end

end

public section

/-! ## The regions that the code does not write -/

section
variable [Host] {k : Nat} {c : Call} {it : BitVec 64} {s : Nat} {inP : Bool} {M : DataMem → Prop}
  {R : BitVec 64 → Prop}

/-- **A byte of the window's record or of `TOPOLOGY`** (regions `1` and `5`) at a cut from 461 on is the entry's. -/
theorem at2_same {A : Cut2} (hAr : A.rs = gaRs) (hAd : A.dirty = dirtyG) (hAo : A.ro = [1, 2, 5, 6])
    (hAb : A.born = [7]) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) A P g st (rtRel R)) {r : Nat} (hr : r = 1 ∨ r = 5) {b : BitVec 64}
    {n : Nat} (hb : (A.envAt k g st.data).regions[r]? = some (b, n)) {q : BitVec 64} (hq : InRange b n q)
    (hm : (c.m0.dmem.get? q).isSome) : st.data.dmem.get? q = c.m0.dmem.get? q := by
  have hn := hA.wf.noWrap r b n hb
  refine hA.frame q fun h => ?_
  rcases h with h | h | h | h
  · obtain ⟨x, hx, b', sz, hb', h1, h2⟩ := h
    have hro : ∀ j, j = 0 ∨ j = 3 ∨ j = 7 → j ∉ (A.envAt k g st.data).roRegions := fun j hj => by
      show j ∉ A.ro
      rw [hAo]
      rcases hj with rfl | rfl | rfl <;> decide
    have key : ∀ (b1 : BitVec 64) (n1 : Nat), x.1 ≠ r → x.1 = 0 ∨ x.1 = 3 ∨ x.1 = 7 →
        (A.envAt k g st.data).regions[x.1]? = some (b1, n1) → InRange b1 n1 q → False := fun b1 n1 hne hj hb1 hin => by
      have h3 := hA.wf.disjointOf x.1 r b1 b n1 n (hro _ hj) hne hb1 hb
      have hn1 := hA.wf.noWrap x.1 b1 n1 hb1
      rw [NativeRustcX64.Sym.inRange_iff hn] at hq
      rw [NativeRustcX64.Sym.inRange_iff hn1] at hin
      omega
    rw [hAd] at hx
    have hb1 : (A.envAt k g st.data).regions[x.1]? = some (b', sz) := hb'
    simp only [dirtyG, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have hs : some (g 17, fsz + 8) = some (b', sz) :=
        (regions_at (A := A) (r := 0) (j := 17) (n := fsz + 8) (by rw [hAr]; rfl)).symm.trans hb1
      cases hs
      exact key (g 17) (fsz + 8) (by omega) (.inl rfl) hb1 (inR (Nat.le_trans (Nat.le_add_right _ _) h1)
        (Nat.lt_of_lt_of_le h2 (Nat.add_le_add_left (show 624 ≤ fsz + 8 by decide) _)))
    · have hs : some (g 8, 32) = some (b', sz) :=
        (regions_at (A := A) (r := 3) (j := 8) (n := 32) (by rw [hAr]; rfl)).symm.trans hb1
      cases hs
      exact key (g 8) 32 (by omega) (.inr (.inl rfl)) hb1 (inR (Nat.le_trans (Nat.le_add_right _ _) h1)
        (Nat.lt_of_lt_of_le h2 (Nat.add_le_add_left (show 8 ≤ 32 by decide) _)))
    · have hs : some (g 81, 1) = some (b', sz) :=
        (regions_at (A := A) (r := 7) (j := 81) (n := 1) (by rw [hAr]; rfl)).symm.trans hb1
      cases hs
      exact key (g 81) 1 (by omega) (.inr (.inr rfl)) hb1 (inR (Nat.le_trans (Nat.le_add_right _ _) h1) h2)
  · exact h
  · have hnb : r ∉ A.born := by
      rw [hAb]
      rcases hr with rfl | rfl <;> decide
    obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hn hq
    exact hA.outer r b n hb hnb i hi h
  · unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at hm
    cases hm

/-- **The setup's loads** at `c461k` are the entry's window. -/
theorem Call.loadsW (hp : Pre c) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c461k P g st (rtRel R)) : c.LoadsW (c461k.envAt k g st.data) := by
  obtain ⟨_, _, -, hrdx, hwin, -⟩ := hp.args
  obtain ⟨hall, -⟩ := hp.entry_facts
  obtain ⟨-, mW⟩ := hall (reg c.m0 .rdx, 33) (by simp)
  have hb1 : (c461k.envAt k g st.data).regions[1]? = some (reg c.m0 .rdx, 33) :=
    (regions_at (A := c461k) (r := 1) (j := Reg64.rdx.idx) (n := 33) rfl).trans
      (congrArg (fun x => some (x, 33)) (hA.fixed.regs .rdx))
  have win : ∀ {o v : Nat}, o + 8 ≤ 32 → UsizeAt c.m0.dmem (off c.a.win o) v →
      (c461k.envAt k g st.data).load 1 o 8 = BitVec.ofNat 64 v := by
    intro o v ho hw
    have hw' : UsizeAt c.m0.dmem (reg c.m0 .rdx + BitVec.ofNat 64 o) v := by
      rw [hrdx]
      exact hw
    refine ProverAsm.Bus.X64.Coarsen.load_usize hb1 (ProverAsm.Bus.X64.UsizeAt.of_eq hw' fun j hj => ?_)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact at2_same (A := c461k) rfl rfl rfl rfl hA (.inl rfl) hb1 (in_off (by omega) (by decide)) (mW _ (by omega))
  have h0 : UsizeAt c.m0.dmem (off c.a.win 0) c.a.w.toNat := by
    rw [show off c.a.win 0 = c.a.win from BitVec.add_zero _]
    exact hwin.1
  exact ⟨(win (by decide) h0).trans (ofNat_of_toNat rfl).symm, win (by decide) hwin.2.1, win (by decide) hwin.2.2.1,
    win (by decide) hwin.2.2.2.1⟩

/-- **A `TOPOLOGY` word** at `c602` is the entry's. -/
theorem Call.topoW (hp : Pre c) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c602 P g st (rtRel R)) {o v : Nat} (ho : o + 8 ≤ 20)
    (hw : WordAt c.m0.dmem (addrOf topologyLabel + BitVec.ofNat 64 o) 8 v) :
    (c602.envAt k g st.data).load 5 o 8 = BitVec.ofNat 64 v := by
  obtain ⟨hall, -⟩ := hp.entry_facts
  obtain ⟨-, mT⟩ := hall (addrOf topologyLabel, 20) (by simp)
  have hb5 : (c602.envAt k g st.data).base 5 = addrOf topologyLabel := hA.m.labels topologyLabel 5 rfl
  obtain ⟨b, hb⟩ : ∃ b, (c602.envAt k g st.data).regions[5]? = some (b, 20) := by
    obtain ⟨j, hj⟩ : ∃ j, c602.rs[5]? = some (j, 20) := ⟨_, rfl⟩
    exact ⟨g j, regions_at hj⟩
  obtain rfl : b = addrOf topologyLabel := (Env.base_eq hb).symm.trans hb5
  refine ProverAsm.Commit.X64.LeafHash.load_of_wordAt (by decide) ?_
  rw [hb5]
  refine ProverAsm.Runtime.WordAt.of_agree hw fun j hj => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact at2_same (A := c602) rfl rfl rfl rfl hA (.inr rfl) hb (in_off (by omega) (by decide)) (mT _ (by omega))

/-! ## 461 to 602 -/

omit [Host] in
/-- The batch at a leaf of a pass that does not read the lanes: RBX's low byte `0`, R15 `1`. -/
theorem leaf_batchW [Kraken.Labels] {S : SState} {E : Env} (h15 : regV S .r15 = .ite gaT3 (.lit 8) (.lit 1))
    (htag : tagOk S = true) (ht3 : gaT3.eval E = false) :
    ((regV S .rbx).eval E).toNat % 256 = 0 ∧ (regV S .r15).eval E = 1#64 := by
  have e15 : (regV S .r15).eval E = 1#64 := by
    rw [h15]
    exact ite_f3 ht3 _ _
  rcases tag_of_ok htag E with ⟨-, h2⟩ | h
  · rw [e15] at h2
    exact absurd h2 (by decide)
  · exact h

omit [Host] in
/-- The setup's second test of the tag, for a source in the window. -/
theorem tagLowB_win [Kraken.Labels] {E : Env} (h : E.vars 82 = BitVec.ofNat 64 (winSrc inP).tag) :
    tagLowB.eval E = !inP := by
  show (!CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (E.vars 82) (BitVec.ofNat 64 18446744073709551615))
    (BitVec.ofNat 64 2)) = _
  rw [h]
  cases inP <;> decide +kernel

/-- **A leaf into `c602`** of a pass whose source is in the window. -/
theorem Call.leafW602 (hp : Pre c) (hs : c.LayerOk s) (hM : c.Stable it M) {g : Nat → BitVec 64}
    {st s1 : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c461k (c.WAt it s (winSrc inP).tag) g st (rtRel R))
    (hd : M st.data.dmem) {S : SState} (hL : LeafL S)
    (hv : PassWords c.a.w (c.gpAt s) (winSrc inP) (gOf (σ602 S) (c461k.envAt k g st.data)))
    (hm : Match (c461k.envAt k g st.data) S s1.data) (hpc : s1.pc = Host.addrOf (k + c602.i)) :
    c.LandsM k R M c602 (c.WGa it s inP) s1 := by
  obtain ⟨hok, hcov, h12, h14, h15, htag⟩ := hL
  obtain ⟨eG, eStep⟩ := hA.p.vals hp hs (E := c461k.envAt k g st.data) rfl
  obtain ⟨hbx, hr15⟩ := leaf_batchW (E := c461k.envAt k g st.data) h15 htag (gaT3_win hA.p.tag)
  obtain ⟨s83, s84, s85, s86⟩ := σ602_vals S (c461k.envAt k g st.data)
  obtain ⟨-, -, -, hG, hN63, hstep⟩ := hs.lt hp
  have hr := Call.wEdge (A := c461k) (B := c602) (σ := σ602 S) (P' := c.WGa it s inP) rfl rfl rfl rfl hM hA hA.p hd hm
    hpc hok hcov (σ602_ge S) fun hD' => ⟨hD', ?_, ?_, ?_, ?_, hv⟩
  · exact ⟨⟨_, hr.1⟩, hr.2⟩
  · rw [s83, h12, eG, toNat_lit (by omega)]
  · rw [s84, h14, eStep, toNat_lit hstep]
  · rw [s85]
    exact hbx
  · rw [s86]
    exact hr15

/-- **The divisions' results as ghosts.** -/
theorem Call.ghostsW {t : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c461k (c.WAt it s t) g st (rtRel R)) (q m : BitVec 64) :
    ∃ g1, At2 k c.m0 fsz c.Out (fun _ _ => False) c461k (c.WAt it s t) g1 st (rtRel R) ∧
      g1 90 = q ∧ g1 91 = m ∧ g1 92 = q ∧ g1 93 = m := by
  obtain ⟨f90, f91, f92, f93⟩ := c461k_free
  have hrs : ∀ j, 90 ≤ j → ∀ x ∈ c461k.rs, x.1 ≠ j := fun j hj x hx => by
    have : ∀ x ∈ c461k.rs, x.1 < 90 := by decide
    have := this x hx
    omega
  have upd : ∀ (g' : Nat → BitVec 64) (j : Nat) (x : BitVec 64),
      At2 k c.m0 fsz c.Out (fun _ _ => False) c461k (c.WAt it s t) g' st (rtRel R) → 90 ≤ j →
      stFree (some j) c461k.S = true →
      At2 k c.m0 fsz c.Out (fun _ _ => False) c461k (c.WAt it s t) (setG g' j x) st (rtRel R) :=
    fun g' j x hA' hj hS => hA'.update (by omega) (hrs j hj) hS (fun _ => Iff.rfl)
      (hA'.p.congr (fun i hi => setG_ne (by omega)) rfl)
  have a1 := upd g 90 q hA (by decide) f90
  have a2 := upd _ 91 m a1 (by decide) f91
  have a3 := upd _ 92 q a2 (by decide) f92
  have a4 := upd _ 93 m a3 (by decide) f93
  refine ⟨_, a4, ?_, ?_, ?_, ?_⟩
  · rw [setG_ne (by decide), setG_ne (by decide), setG_ne (by decide), setG_eq]
  · rw [setG_ne (by decide), setG_ne (by decide), setG_eq]
  · rw [setG_ne (by decide), setG_eq]
  · rw [setG_eq]

omit [Host] in
/-- The stream test's first condition: `num_ntts` is a multiple of `8`. -/
theorem num_eight [Kraken.Labels] {E : Env} {n : Nat} (l16 : E.load 1 16 8 = BitVec.ofNat 64 n)
    (h : SBool.eval E (.not (.cmp .eq .W8 (.bin .and .W8 (.load 1 16 8) (.lit 7)) (.lit 0))) = false) : n % 8 = 0 := by
  have h1 : (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (E.load 1 16 8) (BitVec.ofNat 64 7)) (BitVec.ofNat 64 0)) =
      false := h
  rw [l16, Bool.not_eq_false'] at h1
  have h2 : (low .W8 (BinOp.apply .and .W8 (BitVec.ofNat 64 n) (BitVec.ofNat 64 7)) == low .W8 (BitVec.ofNat 64 0)) =
      true := h1
  have h3 := congrArg BitVec.toNat (beq_iff_eq.mp h2)
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod] at h3
  rw [show 7 = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at h3
  omega

/-- The hypothesis of the setup's walks: a leaf's words, the rows' quotient in the ghost `q`. -/
abbrev Call.WordsAtLeaf (c : Call) (s : Nat) (inP : Bool) (q : Nat) (E : Env) : Prop :=
  ∀ S b, LeafK inP S q b → (b = true → c.a.numNtts % 8 = 0) → PassWords c.a.w (c.gpAt s) (winSrc inP) (gOf (σ602 S) E)

omit [Host] in
/-- With a tag that is not `3`, a leaf for the lanes does not run. -/
theorem no_lanes [Kraken.Labels] {E : Env} (ht3 : gaT3.eval E = false) (h : SBool.eval E (.not gaT3) = false) :
    False := by
  change (!gaT3.eval E) = false at h
  rw [ht3] at h
  cases h

/-- **After the 32-bit division** (491): `c602`. -/
theorem Call.w491 (hp : Pre c) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hs : c.LayerOk s)
    (hM : c.Stable it M) {g : Nat → BitVec 64} {st s1 : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c461k (c.WAt it s (winSrc inP).tag) g st (rtRel R))
    (hd : M st.data.dmem) (hv : c.WordsAtLeaf s inP 92 (c461k.envAt k g st.data))
    (hpc : s1.pc = Host.addrOf (k + 491))
    (hm : Match (c461k.envAt k g st.data) (afterDiv 92 93 Transform.w461.S1) s1.data) :
    Eventually (step1 Host.exe) (c.LandsM k R M c602 (c.WGa it s inP)) s1 := by
  have ht3 : gaT3.eval (c461k.envAt k g st.data) = false := gaT3_win hA.p.tag
  have hlow := tagLowB_win (E := c461k.envAt k g st.data) hA.p.tag
  have hl := Call.loadsW hp hA
  have h8 := num_eight hl.num
  have rep : ∀ {x : Bool}, tagLowB.eval (c461k.envAt k g st.data) = x → inP = !x := fun h => by
    rw [← h, hlow, Bool.not_not]
  refine walk_then hk Transform.w491 hA.wf
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial⟩ hpc hm ⟨fun _ ⟨hm, ⟨_, _, h3, _⟩, hpc⟩ => ?_, fun _ ⟨hm, ⟨_, _, _, h3, _⟩, hpc⟩ => ?_,
      fun _ ⟨hm, ⟨_, h2, _, h3, _⟩, hpc⟩ => ?_, fun _ ⟨_, ⟨_, h1, _⟩, _⟩ => (no_lanes ht3 h1).elim,
      fun _ ⟨_, ⟨_, _, h1, _⟩, _⟩ => (no_lanes ht3 h1).elim, fun _ ⟨_, ⟨_, _, h1, _⟩, _⟩ => (no_lanes ht3 h1).elim,
      fun _ ⟨hm, ⟨_, h3, _⟩, hpc⟩ => ?_, fun _ ⟨hm, ⟨_, _, h3, _⟩, hpc⟩ => ?_,
      fun _ ⟨hm, ⟨_, h2, h3, _⟩, hpc⟩ => ?_, trivial⟩
  · obtain rfl : inP = false := rep h3
    exact .done _ (Call.leafW602 hp hs hM hA hd w491L_0 (hv _ _ w491K_0 nofun) hm hpc)
  · obtain rfl : inP = false := rep h3
    exact .done _ (Call.leafW602 hp hs hM hA hd w491L_0 (hv _ _ w491K_0 nofun) hm hpc)
  · obtain rfl : inP = false := rep h3
    exact .done _ (Call.leafW602 hp hs hM hA hd w491L_1 (hv _ _ w491K_1 fun _ => h8 h2) hm hpc)
  · obtain rfl : inP = true := rep h3
    exact .done _ (Call.leafW602 hp hs hM hA hd w491L_4 (hv _ _ w491K_4 nofun) hm hpc)
  · obtain rfl : inP = true := rep h3
    exact .done _ (Call.leafW602 hp hs hM hA hd w491L_4 (hv _ _ w491K_4 nofun) hm hpc)
  · obtain rfl : inP = true := rep h3
    exact .done _ (Call.leafW602 hp hs hM hA hd w491L_5 (hv _ _ w491K_5 fun _ => h8 h2) hm hpc)

/-- **After the 64-bit division** (486): `c602`. -/
theorem Call.w486 (hp : Pre c) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hs : c.LayerOk s)
    (hM : c.Stable it M) {g : Nat → BitVec 64} {st s1 : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c461k (c.WAt it s (winSrc inP).tag) g st (rtRel R))
    (hd : M st.data.dmem) (hv : c.WordsAtLeaf s inP 90 (c461k.envAt k g st.data))
    (hpc : s1.pc = Host.addrOf (k + 486))
    (hm : Match (c461k.envAt k g st.data) (afterDiv 90 91 Transform.w461.S1) s1.data) :
    Eventually (step1 Host.exe) (c.LandsM k R M c602 (c.WGa it s inP)) s1 := by
  have ht3 : gaT3.eval (c461k.envAt k g st.data) = false := gaT3_win hA.p.tag
  have hlow := tagLowB_win (E := c461k.envAt k g st.data) hA.p.tag
  have hl := Call.loadsW hp hA
  have h8 := num_eight hl.num
  have rep : ∀ {x : Bool}, tagLowB.eval (c461k.envAt k g st.data) = x → inP = !x := fun h => by
    rw [← h, hlow, Bool.not_not]
  refine walk_then hk Transform.w486 hA.wf
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial⟩ hpc hm ⟨fun _ ⟨hm, ⟨_, _, h3, _⟩, hpc⟩ => ?_, fun _ ⟨hm, ⟨_, _, _, h3, _⟩, hpc⟩ => ?_,
      fun _ ⟨hm, ⟨_, h2, _, h3, _⟩, hpc⟩ => ?_, fun _ ⟨_, ⟨_, h1, _⟩, _⟩ => (no_lanes ht3 h1).elim,
      fun _ ⟨_, ⟨_, _, h1, _⟩, _⟩ => (no_lanes ht3 h1).elim, fun _ ⟨_, ⟨_, _, h1, _⟩, _⟩ => (no_lanes ht3 h1).elim,
      fun _ ⟨hm, ⟨_, h3, _⟩, hpc⟩ => ?_, fun _ ⟨hm, ⟨_, _, h3, _⟩, hpc⟩ => ?_,
      fun _ ⟨hm, ⟨_, h2, h3, _⟩, hpc⟩ => ?_, trivial⟩
  · obtain rfl : inP = false := rep h3
    exact .done _ (Call.leafW602 hp hs hM hA hd w486L_0 (hv _ _ w486K_0 nofun) hm hpc)
  · obtain rfl : inP = false := rep h3
    exact .done _ (Call.leafW602 hp hs hM hA hd w486L_0 (hv _ _ w486K_0 nofun) hm hpc)
  · obtain rfl : inP = false := rep h3
    exact .done _ (Call.leafW602 hp hs hM hA hd w486L_1 (hv _ _ w486K_1 fun _ => h8 h2) hm hpc)
  · obtain rfl : inP = true := rep h3
    exact .done _ (Call.leafW602 hp hs hM hA hd w486L_4 (hv _ _ w486K_4 nofun) hm hpc)
  · obtain rfl : inP = true := rep h3
    exact .done _ (Call.leafW602 hp hs hM hA hd w486L_4 (hv _ _ w486K_4 nofun) hm hpc)
  · obtain rfl : inP = true := rep h3
    exact .done _ (Call.leafW602 hp hs hM hA hd w486L_5 (hv _ _ w486K_5 fun _ => h8 h2) hm hpc)

/-- **The 32-bit division** (490), both operands below `2^32`. -/
theorem Call.w490 (hp : Pre c) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hs : c.LayerOk s)
    (hM : c.Stable it M) {g : Nat → BitVec 64} {st s1 : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c461k (c.WAt it s (winSrc inP).tag) g st (rtRel R))
    (hd : M st.data.dmem) (hl : c.LoadsW (c461k.envAt k g st.data)) (hL : c.a.windowRows * c.a.numNtts < 2 ^ 32)
    (hn : c.a.numNtts < 2 ^ 32) (hn0 : 0 < c.a.numNtts)
    (e92 : g 92 = BitVec.ofNat 64 (c.a.windowRows * c.a.numNtts / c.a.numNtts))
    (e93 : g 93 = BitVec.ofNat 64 (c.a.windowRows * c.a.numNtts % c.a.numNtts))
    (hv : c.WordsAtLeaf s inP 92 (c461k.envAt k g st.data)) (hpc : s1.pc = Host.addrOf (k + 490))
    (hm : Match (c461k.envAt k g st.data) Transform.w461.S1 s1.data) :
    Eventually (step1 Host.exe) (c.LandsM k R M c602 (c.WGa it s inP)) s1 := by
  obtain ⟨dt, pc⟩ := s1
  change pc = Host.addrOf (k + 490) at hpc
  subst hpc
  change Match _ Transform.w461.S1 dt at hm
  obtain ⟨hrax, hr11, hrdx⟩ := div_regs hm hl.len hl.num
  obtain ⟨hq, hr⟩ := udiv32_nat hL hn
  exact Eventually.bind (step_div (Or.inl rfl) (r := .r11) (i := 92) (j := 93)
    (placed_infix hk code_div461.2) hm (by rw [hrdx]; rfl)
    (by rw [hr11]; exact ProverAsm.Commit.X64.Absorb.low32_ne hn hn0)
    (by rw [hrax, hr11, hq]; exact e92) (by rw [hrax, hr11, hr]; exact e93)) fun _ ⟨hps, hms⟩ =>
      Call.w491 hp hk hs hM hA hd hv hps hms

/-- **The 64-bit division** (485). -/
theorem Call.w485 (hp : Pre c) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hs : c.LayerOk s)
    (hM : c.Stable it M) {g : Nat → BitVec 64} {st s1 : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c461k (c.WAt it s (winSrc inP).tag) g st (rtRel R))
    (hd : M st.data.dmem) (hl : c.LoadsW (c461k.envAt k g st.data)) (hL : c.a.windowRows * c.a.numNtts < 2 ^ 64)
    (hn : c.a.numNtts < 2 ^ 64) (hn0 : 0 < c.a.numNtts)
    (e90 : g 90 = BitVec.ofNat 64 (c.a.windowRows * c.a.numNtts / c.a.numNtts))
    (e91 : g 91 = BitVec.ofNat 64 (c.a.windowRows * c.a.numNtts % c.a.numNtts))
    (hv : c.WordsAtLeaf s inP 90 (c461k.envAt k g st.data)) (hpc : s1.pc = Host.addrOf (k + 485))
    (hm : Match (c461k.envAt k g st.data) Transform.w461.S1 s1.data) :
    Eventually (step1 Host.exe) (c.LandsM k R M c602 (c.WGa it s inP)) s1 := by
  obtain ⟨dt, pc⟩ := s1
  change pc = Host.addrOf (k + 485) at hpc
  subst hpc
  change Match _ Transform.w461.S1 dt at hm
  obtain ⟨hrax, hr11, hrdx⟩ := div_regs hm hl.len hl.num
  obtain ⟨hq, hr⟩ := ProverAsm.Commit.X64.Absorb.div64_apply (c.a.windowRows * c.a.numNtts) c.a.numNtts hL hn
  exact Eventually.bind (step_div (Or.inr rfl) (r := .r11) (i := 90) (j := 91)
    (placed_infix hk code_div461.1) hm (by rw [hrdx]; rfl)
    (by rw [hr11]; exact ProverAsm.Commit.X64.Absorb.ofNat_ne hn hn0)
    (by rw [hrax, hr11, hq]; exact e90) (by rw [hrax, hr11, hr]; exact e91)) fun _ ⟨hps, hms⟩ =>
      Call.w486 hp hk hs hM hA hd hv hps hms

/-- **From a pass's head to its dispatch's head** (602). The stop at 1896 is refuted. -/
theorem Call.w461 (hp : Pre c) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hs : c.LayerOk s)
    (hM : c.Stable it M) {st : MachineState} (hA : c.LandsM k R M c461k (c.WAt it s (winSrc inP).tag) st) :
    Eventually (step1 Host.exe) (c.LandsM k R M c602 (c.WGa it s inP)) st := by
  obtain ⟨⟨g0, hA0⟩, hd⟩ := hA
  obtain ⟨_, _, -, -, hwin, -⟩ := hp.args
  have hn0 := hp.num_pos
  have hL : c.a.windowRows * c.a.numNtts < 2 ^ 64 := hwin.2.1.1
  have hn : c.a.numNtts < 2 ^ 64 := hwin.2.2.1.1
  obtain ⟨g, hA, e90, e91, e92, e93⟩ := Call.ghostsW hA0
    (BitVec.ofNat 64 (c.a.windowRows * c.a.numNtts / c.a.numNtts))
    (BitVec.ofNat 64 (c.a.windowRows * c.a.numNtts % c.a.numNtts))
  have hl := Call.loadsW hp hA
  have hv : ∀ {q : Nat}, g q = BitVec.ofNat 64 (c.a.windowRows * c.a.numNtts / c.a.numNtts) →
      c.WordsAtLeaf s inP q (c461k.envAt k g st.data) := fun hq _ _ hW h8 =>
    Call.wordsW hp hs hA.p rfl hl (by rw [hq, Nat.mul_div_cancel _ hn0]) h8 hW
  obtain ⟨c0, c32⟩ := div_conds hl.len hl.num hL hn
  refine At2.walk (cuts := gCuts) (jt := jt) hk hA Transform.w461 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨_, hc, _⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · -- 1896, the stop for `num_ntts = 0`
    exact absurd (c0 hc.1) (Nat.ne_of_gt hn0)
  · obtain ⟨hL32, hn32⟩ := c32 hc.1
    exact Call.w490 hp hk hs hM hA hd hl hL32 hn32 hn0 e92 e93 (hv e92) hpc hm
  · exact Call.w485 hp hk hs hM hA hd hl hL hn hn0 e90 e91 (hv e90) hpc hm

/-! ## 602 to the dispatch's edges -/

omit [Host] in
/-- **The task count** of a pass that does not read the lanes: the step. -/
theorem gaN_evalW [Kraken.Labels] {E : Env} (h85 : (E.vars 85).toNat % 256 = 0) :
    (gaN.eval E).toNat = (E.vars 84).toNat := by
  have hlo : low .W8 (UnOp.apply .trunc .W8 (E.vars 85)) = 0#8 := by
    apply BitVec.eq_of_toNat_eq
    rw [show (0#8).toNat = 0 from rfl]
    simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, Nat.reducePow]
    omega
  have hB : gaB.eval E = BitVec.ofNat 64 0 := by
    show (BitVec.ofNat 64 0).replaceLow (low .W8 (UnOp.apply .trunc .W8 (E.vars 85))) = _
    rw [hlo]
    decide +kernel
  show (BinOp.apply .shr .W64 (E.vars 84) (UnOp.apply .trunc .W32
    (BinOp.apply .add .W64 (gaB.eval E) (BinOp.apply .mul .W64 (gaB.eval E) (BitVec.ofNat 64 2))))).toNat = _
  rw [hB, show UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (BitVec.ofNat 64 0)
    (BinOp.apply .mul .W64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 2))) = BitVec.ofNat 64 0 by decide +kernel]
  simp only [BinOp.apply, low_W64, ext_W64, shiftCount_table 0 (by decide)]
  show (E.vars 84 >>> 0).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]

/-- **A leaf of the dispatch's head**, at `B`, with the task count. -/
theorem Call.leafWN (hM : c.Stable it M) {g : Nat → BitVec 64} {st s1 : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c602 (c.WGa it s inP) g st (rtRel R)) (hd : M st.data.dmem) {B : Cut2}
    (hBr : B.rs = gaRs) (hBa : B.aliases = gaA) (hBb : B.bounds = []) {S : SState}
    (hm : Match (c602.envAt k g st.data) S s1.data) (hpc : s1.pc = Host.addrOf (k + B.i))
    (hok : edgeOk2 σ87 c602 B 8 S dirtyG = true) (hcov : (c602.dirty ++ dirtyG).all (covered σ87 [] c602 B) = true)
    {Q : Prop} (hQ : Q) : c.LandsM k R M B (fun g d => c.WGaN it s inP g d ∧ Q) s1 := by
  obtain ⟨s87, slo⟩ := σ87_vals (c602.envAt k g st.data)
  have hn : (gaN.eval (c602.envAt k g st.data)).toNat = c.stepAt s :=
    (gaN_evalW (E := c602.envAt k g st.data) hA.p.bit).trans hA.p.step
  have hr := Call.wEdge (A := c602) (B := B) (σ := σ87) (P' := fun g d => c.WGaN it s inP g d ∧ Q) rfl hBr hBa hBb hM hA
    hA.p.toWAt hd hm hpc hok hcov (by decide)
    fun hD' => ⟨⟨hD', ?_, ?_, ?_, ?_, hA.p.words.congr fun j hj => slo j (by omega)⟩, hQ⟩
  · exact ⟨⟨_, hr.1⟩, hr.2⟩
  · rw [slo 83 (by decide)]
    exact hA.p.layers
  · rw [slo 84 (by decide)]
    exact hA.p.step
  · rw [slo 86 (by decide)]
    exact hA.p.batch
  · rw [s87]
    exact hn

/-- **The dispatch's head**: the inline path (`c722`) or the pool's (`c619`). -/
theorem Call.w602 (hp : Pre c) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hM : c.Stable it M)
    {st : MachineState} (hA : c.LandsM k R M c602 (c.WGa it s inP) st) :
    Eventually (step1 Host.exe)
      (fun s1 => c.LandsM k R M c722 (c.WInl it s inP) s1 ∨ c.LandsM k R M c619 (c.WPool it s inP) s1) st := by
  obtain ⟨⟨g, hA⟩, hd⟩ := hA
  have hn : (gaN.eval (c602.envAt k g st.data)).toNat = c.stepAt s :=
    (gaN_evalW (E := c602.envAt k g st.data) hA.p.bit).trans hA.p.step
  obtain ⟨perf, eff, hw0, hw8, -, hTpe, -⟩ := hp.topo
  have t0 : (c602.envAt k g st.data).load 5 0 8 = BitVec.ofNat 64 perf :=
    Call.topoW hp hA (by decide) (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hw0)
  have t8 : (c602.envAt k g st.data).load 5 8 8 = BitVec.ofNat 64 eff := Call.topoW hp hA (by decide) hw8
  obtain ⟨hult, hone⟩ := head_tests hn t0 t8 hTpe hp.T_lt
  refine At2.walk (cuts := [619, 722, 758, 1497]) (jt := jt) hk hA Transform.w602
    ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun s1 ⟨hm, hc, hpc⟩ => ?_, fun s1 ⟨hm, hc, hpc⟩ => ?_, fun s1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- fewer than two tasks
    have h0 : c.stepAt s < 2 := of_decide_eq_true (hult.symm.trans hc.1)
    exact .done _ (Or.inl (Call.leafWN hM hA hd (B := c722) rfl rfl rfl hm hpc w602_0 w602_cov.1
      (Q := c.stepAt s < 2 ∨ c.T ≤ 1) (Or.inl h0)))
  · -- one thread
    have h0 : c.T ≤ 1 := of_decide_eq_true (hone.symm.trans hc.1)
    exact .done _ (Or.inl (Call.leafWN hM hA hd (B := c722) rfl rfl rfl hm hpc w602_1 w602_cov.1
      (Q := c.stepAt s < 2 ∨ c.T ≤ 1) (Or.inr h0)))
  · -- two tasks and two threads or more
    have h0 : ¬ c.T ≤ 1 := of_decide_eq_false (hone.symm.trans hc.1)
    have h1 : ¬ c.stepAt s < 2 := of_decide_eq_false (hult.symm.trans hc.2.1)
    exact .done _ (Or.inr (Call.leafWN hM hA hd (B := c619) rfl rfl rfl hm hpc w602_2 w602_cov.2
      (Q := 2 ≤ c.stepAt s ∧ 2 ≤ c.T) ⟨by omega, by omega⟩))

/-- **The inline path to its call** (728): the step is at least `1`, so the way out at 452 is not taken. -/
theorem Call.w722 (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hM : c.Stable it M) {st : MachineState}
    (hA : c.LandsM k R M c722 (c.WInl it s inP) st) :
    Eventually (step1 Host.exe) (c.LandsM k R M c728 (c.WInl it s inP)) st := by
  obtain ⟨⟨g, hA⟩, hd⟩ := hA
  obtain ⟨hN, hw⟩ := hA.p
  have h1 : 1 ≤ c.stepAt s := Nat.two_pow_pos _
  refine At2.walk (cuts := [452, 728]) (jt := jt) hk hA Transform.w722 ⟨trivial, trivial, trivial⟩
    ⟨fun s1 ⟨_, hc, _⟩ => ?_, fun s1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · -- 452: the batch above the step
    have h0 : decide ((g 84).toNat < (g 86).toNat) = true :=
      (gt_eval (c722.envAt k g st.data) (.var 86) (.var 84)).symm.trans hc.1
    have h2 := of_decide_eq_true h0
    rw [hN.step, hN.batch, show (1#64).toNat = 1 from rfl] at h2
    omega
  · have slo : ∀ j, gOf [] (c722.envAt k g st.data) j = g j := fun _ => rfl
    have hr := Call.wEdge (A := c722) (B := c728) (σ := []) (P' := c.WInl it s inP) rfl rfl rfl rfl hM hA hN.toWAt hd hm
      hpc w722_1 w722_cov rfl fun hD' => ⟨⟨hD', by rw [slo]; exact hN.layers, by rw [slo]; exact hN.step,
        by rw [slo]; exact hN.batch, by rw [slo]; exact hN.count, hN.words.congr fun j _ => slo j⟩, hw⟩
    exact .done _ ⟨⟨_, hr.1⟩, hr.2⟩

/-- **From a pass's head to its dispatch**: the inline call of the pass's task closure (728), or the pool's path
(619). -/
theorem Call.wDispatch (hp : Pre c) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hs : c.LayerOk s)
    (hM : c.Stable it M) {st : MachineState} (hA : c.LandsM k R M c461k (c.WAt it s (winSrc inP).tag) st) :
    Eventually (step1 Host.exe)
      (fun s1 => c.LandsM k R M c728 (c.WInl it s inP) s1 ∨ c.LandsM k R M c619 (c.WPool it s inP) s1) st := by
  refine (Call.w461 hp hk hs hM hA).bind fun s1 h1 => ?_
  refine (Call.w602 hp hk hM h1).bind fun s2 h2 => ?_
  rcases h2 with h2 | h2
  · exact (Call.w722 hk hM h2).mono fun _ h => .inl h
  · exact .done _ (.inr h2)

end

end

#guard_axioms at2_same
#guard_axioms Call.wDispatch

end ProverX64V3Clmul.Ntt.Transform
