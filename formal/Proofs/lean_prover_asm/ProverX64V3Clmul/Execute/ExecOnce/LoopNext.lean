module

public import ProverX64V3Clmul.Execute.ExecOnce.LoopName0
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): the end of a part, to the next part (835 to 492)

After the ids of part `t` are pushed (835):

- `opt_free`: a `Vec`'s drop between two cuts without a window: a jump over `free`, or `free` of its block;
- `c835_step`: the part's ids' buffer (835 to 841); `c841_step`: the global ids' (841 to 849), `hint_streams`' length
  set (ghost 66);
- `c849_step`: the last part, to the end of the parts' drop (925); else to the next slot (852), region 12;
- `c852_step`: to the loop's head on part `t + 1` (492). `None`'s niche (`-1` for the names' capacity) is dead.

The steps take the facts at the cut as hypotheses and say which ghosts change, so the loop's invariant is free to add
to them.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region VecHdr)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)

@[expose] public section

/-- To the next part's slot (852). -/
def σ852 : List (Nat × Sym) := [(117, .bin .add .W64 (.var 55) (.lit 56))]

/-- To the loop's head on the next part (492). -/
def σ492 : List (Nat × Sym) :=
  [(55, .var 117), (68, .bin .add .W64 (.lit 56) (.var 117)), (71, .load 12 0 8)]

end

public section

/-- The leaves at the end of a part write only the frame. -/
theorem w835 : writesWithin wk835.S0 lim0 = true ∧ writesWithin wk835.S1 lim0 = true ∧
    writesWithin wk841.S0 lim0 = true ∧ writesWithin wk841.S1 lim0 = true ∧ writesWithin wk849.S0 lim0 = true := by
  decide +kernel

theorem ok_c852' : edgeOk2 σ492 c852 lp79 13 wk852.S0 lim0 = true := by decide +kernel

section
variable [Kraken.Labels] {E : Env}

/-- `cmpq $0` on a ghost. -/
theorem cmp0E {j : Nat} : (SBool.cmp .eq .W64 (.var j) (.lit 0)).eval E = decide (E.vars j = 0#64) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]

/-- A ghost that an edge does not name is kept. -/
theorem gOf_off {σ : List (Nat × Sym)} {j : Nat} (h : σ.lookup j = none) : gOf σ E j = E.vars j := by
  unfold gOf sv
  rw [h]
  rfl

end

theorem ofNat_eq {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : BitVec.ofNat 64 x = BitVec.ofNat 64 y) :
    x = y := by
  have h1 := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h1

/-- `a + 56 (t + 1)` is the end `a + 56 T` for the last part only. -/
theorem end_iff {a : BitVec 64} {t T : Nat} (ht : t < T) (hT : 56 * T < 2 ^ 64) :
    a + BitVec.ofNat 64 (56 * (t + 1)) = a + BitVec.ofNat 64 (56 * T) ↔ t + 1 = T := by
  constructor
  · intro h
    have h0 : 56 * (t + 1) < 2 ^ 64 := by omega
    have h1 := ofNat_eq h0 hT ((BitVec.add_right_inj a).mp h)
    clear h h0 hT
    omega
  · rintro rfl
    rfl

variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop} {bl : List Region} {M M' : DataMem → Prop}
  {g0 g : Nat → BitVec 64} {st : MachineState} {P : (Nat → BitVec 64) → MachineData → Prop}

/-- **A `Vec`'s drop**, its blocks `F` (none, or one at ghost `q`), between two cuts without a window: from the leaf
that jumps over `free` and from the one that calls it. -/
theorem opt_free (he : Entry c) (hl : EoLabs c) (hfree : FreeSpec c.rt c.S) {A B : Cut2} (hrsA : A.rs = rs2)
    (hrsB : B.rs = rs2) (hlb : A.labels = labels2) (hdA : A.dirty = lim0) (hdB : B.dirty = lim0)
    (hbA : A.bounds = frameAl) (hbB : B.bounds = frameAl) (haB : B.aliases = []) {σ : List (Nat × Sym)}
    (hσ : ∀ q ∈ σ, 53 ≤ q.1) (h156 : σ.lookup 156 = none) {S0 S1 : SState}
    (hk : edgeOk2 σ A B 12 S0 limP = true ∧ callOk2 σ [] [] A B 12 S1 limP [] [] = true)
    (hW : writesWithin S0 lim0 = true ∧ writesWithin S1 lim0 = true) {q : Nat}
    (hr : S1.reg .rsp = some (.ptr 0 0) ∧ S1.reg .rdi = some (.var q)) {F : List Region}
    (hnd : ∀ b ∈ F, b ∉ bl) (hM : HeldM c (F ++ bl) M) (hM' : HeldM c bl M') (hMM : ∀ d, M d → M' d)
    (hA : AtD k c D A P g st) (hP : PAft c g0 (F ++ bl) M g st.data) :
    (∀ st', Match (A.envAt k g st.data) S0 st'.data → F = [] → st'.pc = Host.addrOf (k + B.i) →
      ∃ g', (∀ j, g' j = gOf σ (A.envAt k g st.data) j) ∧ AtD k c D B (PAft c g0 bl M') g' st') ∧
    ∀ st1 X, Match (A.envAt k g st.data) S1 st1.data → F = [X] → g q = X.1 →
      Stop.Ok (A.envAt k g st.data) k st1 (.call "free" B.i) →
      Eventually (step1 Host.exe) (fun st' ↦ ∃ g', (∀ j, g' j = gOf σ (A.envAt k g st.data) j) ∧
        AtD k c D B (PAft c g0 bl M') g' st') st1 := by
  have hrs : A.rs = baseRs ++ [(52, 32), (156, 16)] := hrsA
  have hrs' : B.rs = baseRs ++ [(52, 32), (156, 16)] := hrsB
  refine ⟨fun st' hm hF hpc ↦ ?_, fun st1 X hm hF hq hpc ↦ ?_⟩
  · subst hF
    have hlow : ∀ j < 53, gOf σ (A.envAt k g st.data) j = g j := fun j hj ↦ gOf_below (n := 53) hσ hj
    have hL : PAft c g0 bl M (gOf σ (A.envAt k g st.data)) st'.data := hP.leaf he hrs hA hM hm hW.1 hlow
    exact ⟨_, fun _ ↦ rfl, At2.next hA hm hpc hk.1 (fresh2_none (by rw [hrsB]; decide))
      (fun q hq ↦ by rw [haB] at hq; cases hq)
      (fun q hq ↦ frameAl_carry (A := A) (B := B) (g := g) (d := st.data) (mA := []) (mB := [])
        (hrsA.trans (List.append_nil _).symm) (hrsB.trans (List.append_nil _).symm) (hlow 17 (by decide))
        (gOf_off h156) (fun q hq ↦ hA.m.bounds q.1 q.2 (show q ∈ A.bounds by rw [hbA]; exact hq)) q
        (by rw [hbB] at hq; exact hq))
      (fun a ha ↦ frame_covD (A := A) (B := B) hrs hrs' hdA hdB (hlow 17 (by decide)) a
        (ha.imp_left fun h ↦ inLim_append.mpr ((inLim_append.mp h).imp_right (limP_off hrsA))))
      { hL with mem := hMM _ hL.mem }⟩
  · subst hF
    exact free_ret he hl hfree hrsA hrsB hlb hdA hdB hbA hbB haB hσ h156 hk.2 hW.2 (fun _ h ↦ limP_off hrsA h) hr hq
      (hnd X (List.mem_singleton_self _)) hM hM' hMM hA hP hm hpc

/-- **835's step**: the part's ids' buffer freed if it has one. -/
theorem c835_step (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hfree : FreeSpec c.rt c.S) {v : VecHdr}
    (h87 : g 87 = v.cap) (h88 : g 88 = v.ptr) (hnd : ∀ b ∈ v.block 4, b ∉ bl) (hM : HeldM c (v.block 4 ++ bl) M)
    (hM' : HeldM c bl M') (hMM : ∀ d, M d → M' d) (hA : AtD k c D c835 P g st)
    (hP : PAft c g0 (v.block 4 ++ bl) M g st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', (∀ j, g' j = g j) ∧ AtD k c D c841 (PAft c g0 bl M') g' st') st := by
  obtain ⟨w0, w1, -⟩ := w835
  have h := opt_free he hl hfree (A := c835) (B := c841) rfl rfl rfl rfl rfl rfl rfl rfl
    (fun q hq ↦ absurd hq List.not_mem_nil) rfl ok_c835 ⟨w0, w1⟩ call_c835_1 hnd hM hM' hMM hA hP
  refine At2.walk hp hA wk835 ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (h.1 st' hm ?_ hpc), fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have h0 : g 87 = 0 := of_decide_eq_true (cmp0E.symm.trans hc.1)
    unfold VecHdr.block
    rw [ite_eq_left (h87.symm.trans h0)]
  · have h0 : g 87 ≠ 0 := of_decide_eq_false (cmp0E.symm.trans hc.1)
    exact h.2 st1 (v.ptr, 4 * v.cap.toNat) hm (by
      unfold VecHdr.block
      rw [ite_eq_right fun h1 ↦ h0 (h87.trans h1)]) h88 hpc

/-- **841's step**: the global ids' buffer freed if the part has names; `hint_streams`' length (ghost 66) is the count
at ghost 112. -/
theorem c841_step (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hfree : FreeSpec c.rt c.S) {n : Nat}
    (h85 : g 85 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) (hnd : ∀ b ∈ hsBlk n (g 72), b ∉ bl)
    (hM : HeldM c (hsBlk n (g 72) ++ bl) M) (hM' : HeldM c bl M') (hMM : ∀ d, M d → M' d)
    (hA : AtD k c D c841 P g st) (hP : PAft c g0 (hsBlk n (g 72) ++ bl) M g st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', (∀ j, j ≠ 66 → g' j = g j) ∧ g' 66 = g 112 ∧
      AtD k c D c849 (PAft c g0 bl M') g' st') st := by
  obtain ⟨-, -, w0, w1, -⟩ := w835
  have h := opt_free he hl hfree (A := c841) (B := c849) rfl rfl rfl rfl rfl rfl rfl rfl
    (σ := [(66, .var 112)]) (by simp) rfl ok_c841 ⟨w0, w1⟩ call_c841_1 hnd hM hM' hMM hA hP
  have fin : ∀ st' : MachineState, (∃ g', (∀ j, g' j = gOf [(66, .var 112)] (c841.envAt k g st.data) j) ∧
      AtD k c D c849 (PAft c g0 bl M') g' st') →
      ∃ g', (∀ j, j ≠ 66 → g' j = g j) ∧ g' 66 = g 112 ∧ AtD k c D c849 (PAft c g0 bl M') g' st' := by
    rintro st' ⟨g', hg, hB⟩
    refine ⟨g', fun j hj ↦ (hg j).trans (gOf_off ?_), hg 66, hB⟩
    rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hj]
    rfl
  have hz : g 85 = 0 ↔ n = 0 := by
    rw [h85, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
    rfl
  refine At2.walk hp hA wk841 ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (fin st' (h.1 st' hm ?_ hpc)), fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have h0 : g 85 = 0 := of_decide_eq_true (cmp0E.symm.trans hc.1)
    unfold hsBlk
    rw [ite_eq_left (hz.mp h0)]
  · have h0 : g 85 ≠ 0 := of_decide_eq_false (cmp0E.symm.trans hc.1)
    exact (h.2 st1 (g 72, 4 * n) hm (hsBlk_pos (fun h1 ↦ h0 (hz.mpr h1)) _) rfl hpc).mono fin

/-- **849's step**, part `t` of `T` done: the last, to 925; else to the next slot (852). -/
theorem c849_step (hp : Placed code k) (he : Entry c) (hl : EoLabs c) {t T : Nat} (ht : t < T)
    (h55 : g 55 = g0 48 + BitVec.ofNat 64 (56 * t)) (h49 : g0 49 = BitVec.ofNat 64 T) (hX : (g0 48, 56 * T) ∈ bl)
    (hM : HeldM c bl M) (hA : AtD k c D c849 P g st) (hP : PAft c g0 bl M g st.data) :
    Eventually (step1 Host.exe) (fun st' ↦
      (t + 1 = T ∧ ∃ g', (∀ j, j ≠ 80 → g' j = g j) ∧ g' 80 = g 68 ∧ AtD k c D c925 (PAft c g0 bl M) g' st') ∨
      (t + 1 < T ∧ ∃ g', (∀ j, j ≠ 117 → g' j = g j) ∧ g' 117 = g0 48 + BitVec.ofNat 64 (56 * (t + 1)) ∧
        AtD k c D c852 (PAft c g0 bl M) g' st')) st := by
  have hrs : c849.rs = baseRs ++ [(52, 32), (156, 16)] := rfl
  obtain ⟨-, -, -, -, hW⟩ := w835
  obtain ⟨hk0, hk1⟩ := ok_c849
  have hk1 : edgeOk2 σ852 c849 c852 12 wk849.S0 limP = true := hk1
  have hT : 56 * T < 2 ^ 64 := by
    obtain ⟨σ', hrt⟩ := hP.rt
    obtain ⟨-, x2, x3, -⟩ := hrt.at'.2.1.2.2 _ ((hrt.live _).mpr (.inl hX))
    have x2' : (g0 48).toNat + 56 * T ≤ 2 ^ 64 := x2
    have x3' : (g0 48).toNat ≠ 0 := fun h ↦ x3 (BitVec.eq_of_toNat_eq h)
    omega
  have e1 : (addc (.var 55) 56).eval (c849.envAt k g st.data) = g0 48 + BitVec.ofNat 64 (56 * (t + 1)) := by
    simp only [addc, Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show (c849.envAt k g st.data).vars 55 = _ from h55, BitVec.add_assoc]
    exact congrArg _ (BitVec.ofNat_add _ _).symm
  have e2 : endS.eval (c849.envAt k g st.data) = g0 48 + BitVec.ofNat 64 (56 * T) := by
    simp only [endS, Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show (c849.envAt k g st.data).vars 48 = g0 48 from hP.ghosts 48 (by decide),
      show (c849.envAt k g st.data).vars 49 = BitVec.ofNat 64 T from (hP.ghosts 49 (by decide)).trans h49,
      ← BitVec.ofNat_mul, Nat.mul_comm]
  have hcnd : (SBool.cmp .eq .W64 (addc (.var 55) 56) endS).eval (c849.envAt k g st.data) = decide (t + 1 = T) := by
    simp only [SBool.eval, CmpOp.apply, low_W64]
    rw [e1, e2, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    exact end_iff ht hT
  have off : ∀ {x : Nat} {s : Sym} {j : Nat}, j ≠ x → gOf [(x, s)] (c849.envAt k g st.data) j = g j :=
    fun hj ↦ gOf_off (by rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hj]; rfl)
  refine At2.walk hp hA wk849 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the last part
    have hpc' : st'.pc = Host.addrOf (k + c925.i) := hpc
    exact .done _ (.inl ⟨of_decide_eq_true (hcnd.symm.trans hc.1), _, fun j hj ↦ off hj, rfl,
      At2.next hA hm hpc' hk0 (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
      (frameAl_carry (A := c849) (B := c925) (g := g) (d := st.data)
        (mA := []) (mB := []) rfl rfl (by rfl) (by rfl)
        fun q hq ↦ hA.m.bounds q.1 q.2 hq)
      (fun a ha ↦ frame_covD (A := c849) (B := c925) (mA := [(52, 32), (156, 16)]) (mB := [(52, 32), (156, 16)])
        rfl rfl rfl rfl (by rfl) a
        (ha.imp_left fun h ↦ inLim_append.mpr ((inLim_append.mp h).imp_right (limP_off rfl))))
      (hP.leaf he hrs hA hM hm hW fun j hj ↦ off (by omega))⟩)
  · -- the next slot
    have hlt : t + 1 < T := by
      have := of_decide_eq_false (hcnd.symm.trans hc.1)
      omega
    have hpc' : st'.pc = Host.addrOf (k + c852.i) := hpc
    have hL : PAft c g0 bl M (gOf σ852 (c849.envAt k g st.data)) st'.data :=
      hP.leaf he hrs hA hM hm hW fun j hj ↦ off (by omega)
    obtain ⟨σ', hrt⟩ := hL.rt
    obtain ⟨v1, v2, v3, -⟩ := slot_heap hrt hX (o := 56 * (t + 1)) (n := 56)
      (show 56 * (t + 1) + 56 ≤ 56 * T by omega) (by decide)
    have h117 : gOf σ852 (c849.envAt k g st.data) 117 = g0 48 + BitVec.ofNat 64 (56 * (t + 1)) := e1
    have v1' : NoWrap (gOf σ852 (c849.envAt k g st.data) 117) 56 := by
      rw [h117]
      exact v1
    have v2' : Mapped st'.data.dmem (gOf σ852 (c849.envAt k g st.data) 117) 56 := by
      rw [h117]
      exact v2
    have v3' : ∀ i < 56, c.fr.Heapish (gOf σ852 (c849.envAt k g st.data) 117 + BitVec.ofNat 64 i) := by
      rw [h117]
      exact v3
    refine .done _ (.inr ⟨hlt, _, fun j hj ↦ off hj, h117, At2.next hA hm hpc' hk1
      (fresh_blk he hl (A := c849) (B := c852) (more := []) rfl rfl hA (w := 117) (n := 56) rfl rfl
        (rs2_gOf (by decide)) (by decide) v1' v2' v3')
      (fun q hq ↦ ?_)
      (frameAl_carry (A := c849) (B := c852) (g := g) (d := st.data)
        (mA := []) (mB := [(117, 56)]) rfl rfl (by rfl) (by rfl)
        fun q hq ↦ hA.m.bounds q.1 q.2 hq)
      (fun a ha ↦ frame_covD (A := c849) (B := c852) (mA := [(52, 32), (156, 16)])
        (mB := [(52, 32), (156, 16), (117, 56)]) rfl rfl rfl rfl (by rfl) a
        (ha.imp_left fun h ↦ inLim_append.mpr ((inLim_append.mp h).imp_right (limP_off rfl))))
      hL⟩)
    obtain rfl : q = (.var 117, 12, 0) := List.mem_singleton.mp hq
    exact (BitVec.add_zero _).symm

/-- **852's step**: the slot at `a` (ghost 117) holds a part, to the loop's head (492). -/
theorem c852_step (hp : Placed code k) (he : Entry c) {a : BitVec 64} (h117 : g 117 = a) (hM : HeldM c bl M)
    {cap : Nat} (hcap : ∀ d, M d → WordAt d a 8 cap) (hlt : cap < 2 ^ 63) (hA : AtD k c D c852 P g st)
    (hP : PAft c g0 bl M g st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', (∀ j, j ≠ 55 → j ≠ 68 → j ≠ 71 → g' j = g j) ∧
      g' 68 = 56#64 + a ∧ g' 71 = BitVec.ofNat 64 cap ∧ AtD k c D lp79 (PHead c g0 bl M a) g' st') st := by
  have hrs : c852.rs = baseRs ++ [(52, 32), (156, 16), (117, 56)] := rfl
  have hw := hcap _ hP.mem
  have hld : (c852.envAt k g st.data).load 12 0 8 = BitVec.ofNat 64 cap := by
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf,
      Env.base_eq (show (c852.envAt k g st.data).regions[12]? = some (g 117, 56) from rfl), BitVec.add_zero, h117]
    exact congrArg _ hw.2
  have hcn : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide))]
  refine At2.walk hp hA wk852 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, fun st' ⟨_, hc, _⟩ ↦ ?_, trivial⟩
  · have hpc' : st'.pc = Host.addrOf (k + lp79.i) := hpc
    have hlow : ∀ j < 53, gOf σ492 (c852.envAt k g st.data) j = g j := fun j hj ↦
      gOf_below (n := 53) (by decide) hj
    refine .done _ ⟨_, fun j h1 h2 h3 ↦ gOf_off ?_, ?_, hld, At2.next hA hm hpc' ok_c852' (fresh2_none (by decide))
      (fun q hq ↦ ?_)
      (frameAl_carry (A := c852) (B := lp79) (g := g) (d := st.data)
        (mA := [(117, 56)]) (mB := [(55, 56)]) rfl rfl (by rfl) (by rfl)
        fun q hq ↦ hA.m.bounds q.1 q.2 hq)
      (frame_covD (A := c852) (B := lp79) (mA := [(52, 32), (156, 16), (117, 56)])
        (mB := [(52, 32), (156, 16), (55, 56)]) rfl rfl rfl rfl (by rfl))
      { toPAft := hP.leaf he hrs hA hM hm (edgeOk2_within ok_c852') hlow
        part := h117 }⟩
    · refine List.lookup_eq_none_iff.mpr fun q hq ↦ ?_
      simp only [σ492, List.mem_cons, List.not_mem_nil, or_false] at hq
      simp only [bne_iff_ne, ne_eq]
      rcases hq with rfl | rfl | rfl <;> assumption
    · show Sym.eval (c852.envAt k g st.data) (.bin .add .W64 (.lit 56) (.var 117)) = _
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      exact congrArg (56#64 + ·) h117
    · obtain rfl : q = (.var 55, 12, 0) := List.mem_singleton.mp hq
      exact (BitVec.add_zero _).symm
  · -- `None`: a capacity of `2^64 - 1`
    exfalso
    have h1 : (!(low .W64 ((c852.envAt k g st.data).load 12 0 8) ==
      low .W64 (BitVec.ofNat 64 18446744073709551615))) = false := hc.1
    rw [low_W64, low_W64, hld, Bool.not_eq_false', beq_iff_eq] at h1
    have h2 := congrArg BitVec.toNat h1
    rw [hcn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 18446744073709551615 < 2 ^ 64)] at h2
    rw [h2] at hlt
    exact absurd hlt (by decide)

#guard_axioms c835_step
#guard_axioms c841_step
#guard_axioms c849_step
#guard_axioms c852_step

end

end ProverX64V3Clmul.Execute.ExecOnce
