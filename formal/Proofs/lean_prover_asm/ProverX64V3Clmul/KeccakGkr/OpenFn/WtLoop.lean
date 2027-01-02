module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.WtWalks
public import ProverX64V3Clmul.KeccakGkr.OpenFn.SlotPush
import ProverAsm.Heavy

/-!
# `open`: the loop of the slots' weights (x86-64)

`wt_loop`: from `2560` to `2748`: the new block has the `4096` weights `swF`.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.FieldE (F192 mul mulUnreduced toE_mul toE_add)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.Mle.EqEval (EAt)
open ProverX64V3Clmul.Runtime (wroteAt_get)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt vecBlock)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open LeanVM.Parameters LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

/-- The elements of one entry, by the walks' names. -/
def swEl (x y g i b c : F192) : Nat → F192
  | 0 => x
  | 1 => y
  | 2 => g
  | 3 => i
  | 4 => b
  | 5 => c
  | 6 => mul y g
  | 7 => (mul g b).add c
  | 8 => ⟨limb (mul x i) 0, limb (mul x i) 1, half false (coef (mulUnreduced x i) 2)⟩
  | _ => ⟨half true (coef (mulUnreduced x i) 2), 0, 0⟩

/-- **The weight of an entry.** -/
def swF (x y g : E) (I B C : Nat → E) (i : Nat) : E := (y * g) * (g * B i + C i) + x * I i

/-- The symbolic word has the names `0` to `8` only. -/
def voS : Sym → Bool
  | .lit _ => true
  | .var g => decide (100 ≤ g ∧ g < 109)
  | .bin _ _ a b => voS a && voS b
  | .un _ _ a => voS a
  | _ => false

/-- The environment of the words that the loop keeps. -/
def swR [Kraken.Labels] (c : OCall) (m : MachineData) (x y g : E) : Env := VEnv m c.dc [] [] (slNv (fun _ ↦ 0) (limbN (swEl (lE x) (lE y) (lE g) ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩)))

/-- **The three tables** `I`, `B`, `C`, of `4096` entries each, in blocks of the run. -/
structure SwTabs (bl : List Region) (pI pB pC : BitVec 64 × Nat) (I B C : Nat → E) (d : DataMem) : Prop where
  mI : vecBlock pI ∈ bl
  mB : vecBlock pB ∈ bl
  mC : vecBlock pC ∈ bl
  cap : 4096 ≤ pI.2 ∧ 4096 ≤ pB.2 ∧ 4096 ≤ pC.2
  hI : EsF d pI.1 4096 I
  hB : EsF d pB.1 4096 B
  hC : EsF d pC.1 4096 C

/-- **`i` weights are made**, since the state `s` at the loop's start (directive `2560`). -/
structure SwIn [Host] (k : Nat) (c : OCall) (lines : Nat → BitVec 64 × Nat) (bl : List Region) (sp : Sponge) (pf : List UInt8) (pv : VecHdr) (σ : RtState) (out inP : BitVec 64) (x y g : E) (w : Nat → E) (s : MachineState) (i : Nat) (st : MachineState) : Prop where
  at_ : AtL k c lines ((out, 98304) :: bl) sp pf pv σ 2560 st
  stay : Stay c bl [(0, 16)] s.data.dmem st.data.dmem
  rax : reg st.data .rax = out
  rcx : reg st.data .rcx = BitVec.ofNat 64 (16 + 24 * i)
  rdi : reg st.data .rdi = inP
  rsi : reg st.data .rsi = BitVec.ofNat 64 i
  r8 : reg st.data .r8 = limb (mul (lE y) (lE g)) 2
  r12 : reg st.data .r12 = 4096#64
  r13 : reg st.data .r13 = 4096#64
  r15 : reg st.data .r15 = 4096#64
  fix : ∀ p ∈ swV, Lanes (st.data.zmms.get512 p.1) (p.2.map (·.eval (swR c s.data x y g)))
  new : EsF st.data.dmem out i w

/-- **The weights are made** (directive `2748`). -/
structure SwEnd [Host] (k : Nat) (c : OCall) (lines : Nat → BitVec 64 × Nat) (bl : List Region) (sp : Sponge) (pf : List UInt8) (pv : VecHdr) (σ : RtState) (out slP : BitVec 64) (w : Nat → E) (s st : MachineState) : Prop where
  at_ : AtL k c lines ((out, 98304) :: bl) sp pf pv σ 2748 st
  stay : Stay c bl [(0, 16), (104, 128), (408, 416)] s.data.dmem st.data.dmem
  rax : reg st.data .rax = out
  rcx : reg st.data .rcx = 4096#64
  r12 : reg st.data .r12 = 4096#64
  r13 : reg st.data .r13 = 4096#64
  r14 : reg st.data .r14 = slP
  ws : FWs c st.data.dmem [(104, 0#64), (112, 8#64), (120, 0#64), (408, c.ps + 8#64)]
  new : EsF st.data.dmem out 4096 w

end

public section

/-! ## Values -/

theorem voS_eval [Kraken.Labels] {env env' : Env} (h : ∀ g, 100 ≤ g → g < 109 → env.vars g = env'.vars g) : ∀ {s : Sym}, voS s = true → s.eval env = s.eval env'
  | .lit _, _ => rfl
  | .var g, hs => by
    have := of_decide_eq_true hs
    exact h g this.1 this.2
  | .bin o w a b, hs => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hs
    rw [ev_bin, ev_bin, voS_eval h h1, voS_eval h h2]
  | .un o w a, hs => by rw [ev_un, ev_un, voS_eval h (s := a) hs]
  | .ptr _ _, hs | .label _, hs | .reg _, hs | .load _ _ _, hs | .loadx _ _ _ _, hs | .retAddr, hs | .vreg _ _, hs | .tern _ _ _ _ _, hs | .ite _ _ _, hs => by cases hs

theorem swEl_lo (x y g i b c i' b' c' : F192) {n : Nat} (h : n < 9) : limbN (swEl x y g i b c) n = limbN (swEl x y g i' b' c') n := by
  have h3 : n / 3 < 3 := by omega
  have e : swEl x y g i b c (n / 3) = swEl x y g i' b' c' (n / 3) := by
    generalize n / 3 = q at h3
    interval_cases q <;> simp only [swEl]
  unfold limbN
  rw [e]

/-- A register of two named words. -/
theorem lanes2 [Kraken.Labels] {env : Env} {v : BitVec 512} {i j : Nat} {a b : BitVec 64} (h : Lanes v [a, b]) (ha : env.vars i = a) (hb : env.vars j = b) : Lanes v ([Sym.var i, Sym.var j].map (·.eval env)) := by
  subst ha hb
  exact h

theorem ofE_toE' (u : F192) : lE u.toE = u := by cases u; rfl

/-- The names `24` to `27`. -/
theorem limbN_8 (f : Nat → F192) {a b c : BitVec 64} (h : f 8 = ⟨a, b, c⟩) : limbN f 24 = a ∧ limbN f 25 = b ∧ limbN f 26 = c := by
  refine ⟨?_, ?_, ?_⟩
  · show limb (f 8) 0 = a
    rw [h]; rfl
  · show limb (f 8) 1 = b
    rw [h]; rfl
  · show limb (f 8) 2 = c
    rw [h]; rfl

theorem limbN_9 (f : Nat → F192) {a b c : BitVec 64} (h : f 9 = ⟨a, b, c⟩) : limbN f 27 = a := by
  show limb (f 9) 0 = a
  rw [h]; rfl

theorem swEl_8 (x y g i b c : F192) : swEl x y g i b c 8 = ⟨limb (mul x i) 0, limb (mul x i) 1, half false (coef (mulUnreduced x i) 2)⟩ := by rw [swEl]
theorem swEl_9 (x y g i b c : F192) : swEl x y g i b c 9 = ⟨half true (coef (mulUnreduced x i) 2), 0, 0⟩ := by rw [swEl]; all_goals decide
theorem swEl_6 (x y g i b c : F192) : swEl x y g i b c 6 = mul y g := by rw [swEl]
theorem swEl_7 (x y g i b c : F192) : swEl x y g i b c 7 = (mul g b).add c := by rw [swEl]

/-- The last coefficient, reduced. -/
theorem red_coef (u : ProverAsm.FieldE.F192Unreduced) : ProverAsm.Field.Lanes.red (half false (coef u 2)) (half true (coef u 2)) = limb u.reduce 2 := by
  rw [ProverAsm.FieldE.F192Unreduced.reduce_eq]
  exact (ProverAsm.Field.reduce_eq _).symm

theorem den_swT (x y g i b c : F192) {k : Nat} (hk : k < 3) : den (limbN (swEl x y g i b c)) (swT k) = limb ((mul (mul y g) ((mul g b).add c)).add (mul x i)) k := by
  rw [swT, den_append, den_redT _ _ hk, limb_add, sumE_one, sumE_one, swEl_6, swEl_7]
  congr 1
  obtain ⟨n0, n1, n2⟩ := limbN_8 _ (swEl_8 x y g i b c)
  have n3 := limbN_9 _ (swEl_9 x y g i b c)
  have e0 : ∀ v : BitVec 64, opV 0 v = v := fun v ↦ by simp [opV]
  rcases Nat.lt_or_ge k 2 with h | h
  · rw [ite_eq_left h]
    refine (BitVec.xor_zero).trans ((e0 _).trans ?_)
    show limbN _ (24 + k) = _
    interval_cases k
    · exact n0
    · exact n1
  · obtain rfl : k = 2 := by omega
    rw [ite_eq_right (by omega), den_rdT, n2, n3]
    exact red_coef _

theorem swF_eq (x y g : E) (I B C : Nat → E) (i : Nat) : (mul (mul (lE y) (lE g)) ((mul (lE g) (lE (B i))).add (lE (C i)))).add (mul (lE x) (lE (I i))) = lE (swF x y g I B C i) := by
  rw [← ofE_toE' (F192.add _ _), toE_add, toE_mul, toE_mul, toE_mul, toE_add, toE_mul]
  rfl

section
variable [Kraken.Labels] {env : Env} {S : SState} {m : MachineData}

/-- The lanes of a vector register of a checked leaf. -/
theorem nrm_lanes (hm : Match env S m) {rg : List (Reg64 × Sym)} {vr : List (RegMm × List Sym)} (h : nrm rg vr S = true) {p : RegMm × List Sym} (hp : p ∈ vr) : Lanes (m.zmms.get512 p.1) (p.2.map (·.eval env)) := by
  have h2 := of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 _ hp)
  obtain ⟨u, hu, e⟩ := Option.map_eq_some_iff.mp h2
  have h3 := lanes_of_ok (hm.vregs p.1 u hu)
  rw [← e, List.map_map, show (fun s : Sym ↦ s.eval env) ∘ Sym.hl = fun s ↦ s.eval env from funext fun s ↦ hl_eval s]
  exact h3

theorem vT_sound (hm : Match env S m) {f b : Nat → BitVec 64} (he : env.vars = slNv f b) {r : RegMm} {t t' : List Term} (h : vT r [t, t'] S = true) : Lanes (m.zmms.get512 r) [den b t, den b t'] := by
  unfold vT at h
  split at h
  · next a a' hv =>
    rw [Bool.and_eq_true] at h
    have h3 := lanes_of_ok (hm.vregs _ _ hv)
    simp only [List.map_cons, List.map_nil] at h3
    rwa [hasL_sound he h.1, hasL_sound he h.2] at h3
  · cases h

theorem rT_sound (hm : Match env S m) {f b : Nat → BitVec 64} (he : env.vars = slNv f b) {r : Reg64} {t : List Term} (h : rT r t S = true) : reg m r = den b t := by
  unfold rT at h
  split at h
  · next s hv => exact (hm.regs _ _ hv).trans (hasL_sound he h)
  · cases h

end

section
variable [Host] {k : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {s st : MachineState} {out slP : BitVec 64} {pI pB pC : BitVec 64 × Nat} {x y g : E} {I B C : Nat → E}

omit [Host] in
theorem SwTabs.same {d d' : DataMem} (h : SwTabs bl pI pB pC I B C d) (Y : BlSame bl d d') : SwTabs bl pI pB pC I B C d' :=
  ⟨h.mI, h.mB, h.mC, h.cap, h.hI.same Y h.mI (Nat.mul_le_mul_left _ h.cap.1), h.hB.same Y h.mB (Nat.mul_le_mul_left _ h.cap.2.1), h.hC.same Y h.mC (Nat.mul_le_mul_left _ h.cap.2.2)⟩

omit [Host] in
theorem off16 (p : BitVec 64) (i : Nat) : p + BitVec.ofNat 64 (16 + 24 * i) = p + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 16 := by
  rw [Prove.add_add_ofNat, Nat.add_comm]

/-- **One weight.** -/
theorem wt_entry (hp : Placed openCode k) (he : OEntry c) (T : SwTabs bl pI pB pC I B C s.data.dmem) (fM : ∀ p ∈ swM, WordAt s.data.dmem (c.l + BitVec.ofNat 64 p.1) 8 (p.2.eval (swR c s.data x y g)).toNat)
    (fw : FWs c s.data.dmem [(24, slP), (56, pC.1), (144, pB.1), (376, c.ps), (408, 4096#64), (664, 4096#64)]) {i : Nat} (hi : i < 4096) (Q : SwIn k c lines bl sp pf pv σ out pI.1 x y g (swF x y g I B C) s i st) :
    Eventually (step1 Host.exe) (fun st' ↦ (i + 1 < 4096 ∧ SwIn k c lines bl sp pf pv σ out pI.1 x y g (swF x y g I B C) s (i + 1) st') ∨ (i + 1 = 4096 ∧ SwEnd k c lines bl sp pf pv σ out slP (swF x y g I B C) s st')) st := by
  obtain ⟨H, Y, rax, rcx, rdi, rsi, r8, r12, r13, r15, fix, new⟩ := Q
  have cl : ∀ {b : Region}, b ∈ bl → b ∈ (out, 98304) :: bl := fun h ↦ List.mem_cons_of_mem _ h
  have T0 := T.same Y.bl
  obtain ⟨cI, cB, cC⟩ := T.cap
  obtain ⟨el, hel⟩ : ∃ el, el = swEl (lE x) (lE y) (lE g) (lE (I i)) (lE (B i)) (lE (C i)) := ⟨_, rfl⟩
  -- The names' values.
  have lo : ∀ (f : Nat → BitVec 64) (m : MachineData) (rs : List (BitVec 64 × Nat)) (ro : List Nat), ∀ g', 100 ≤ g' → g' < 109 → (VEnv m c.dc rs ro (slNv f (limbN el))).vars g' = (swR c s.data x y g).vars g' := fun f m rs ro g' h1 h2 ↦ by
    unfold swR
    rw [env_var, env_var]
    unfold slNv
    rw [ite_eq_left (by omega), ite_eq_left (by omega), hel]
    exact swEl_lo _ _ _ _ _ _ _ _ _ (by omega)
  have nm : ∀ (f : Nat → BitVec 64) {n : Nat}, n < 72 → slNv f (limbN el) (100 + n) = limbN el n := fun f {n} hn ↦ by unfold slNv; rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
  have nq : ∀ (f : Nat → BitVec 64) {q o : Nat}, q < 10 → o < 3 → slNv f (limbN el) (100 + (3 * q + o)) = limb (swEl (lE x) (lE y) (lE g) (lE (I i)) (lE (B i)) (lE (C i)) q) o := fun f {q o} hq ho ↦ by
    rw [nm f (by omega), hel]
    unfold limbN
    rw [show (3 * q + o) / 3 = q by omega, show (3 * q + o) % 3 = o by omega]
  have voV : ∀ p ∈ swV, ∀ s ∈ p.2, voS s = true := by decide +kernel
  have voM : ∀ p ∈ swM, voS p.2 = true := by decide +kernel
  have fixE : ∀ (f : Nat → BitVec 64) (m m' : MachineData) (rs : List (BitVec 64 × Nat)) (ro : List Nat), (∀ p ∈ swV, Lanes (m'.zmms.get512 p.1) (p.2.map (·.eval (swR c s.data x y g)))) ↔ ∀ p ∈ swV, Lanes (m'.zmms.get512 p.1) (p.2.map (·.eval (VEnv m c.dc rs ro (slNv f (limbN el))))) :=
    fun f m m' rs ro ↦ forall₂_congr fun p hp ↦ by
      rw [show p.2.map (·.eval (swR c s.data x y g)) = p.2.map (·.eval (VEnv m c.dc rs ro (slNv f (limbN el)))) from List.map_congr_left fun s hs ↦ (voS_eval (lo f m rs ro) (voV p hp s hs)).symm]
  have fMs : ∀ {m : MachineData} (f : Nat → BitVec 64) (rs : List (BitVec 64 × Nat)) (ro : List Nat), Stay c bl [(0, 16)] s.data.dmem m.dmem →
      AllOf (fun w ↦ WordAt m.dmem ((VEnv m c.dc rs ro (slNv f (limbN el))).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (VEnv m c.dc rs ro (slNv f (limbN el)))).toNat) swW := fun {m} f rs ro Y ↦ Cfg.allOf_of_forall fun w hw ↦ by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
    dsimp only
    rw [voS_eval (lo f m rs ro) (voM p hp)]
    have h16 : 16 ≤ p.1 ∧ p.1 + 8 ≤ 840 := by revert p; decide +kernel
    refine (fM p hp).of_agree fun j hj ↦ ?_
    show m.dmem.get? (c.l + _ + _) = _
    rw [Prove.add_add_ofNat]
    exact Y.fr _ (by omega) fun ab hab hin ↦ by rw [List.mem_singleton.mp hab] at hin; dsimp only at hin; omega
  have hcmp : ∀ {a : Nat}, a < 2 ^ 64 → (CmpOp.eq.apply .W64 (BitVec.ofNat 64 4096) (BitVec.ofNat 64 a)) = decide (4096 = a) := fun h ↦ ProverX64V3Clmul.Trace.eq_apply (by decide) h
  have sub : ∀ {p : BitVec 64 × Nat} {m : MachineData} {σ' : RtState}, vecBlock p ∈ bl → 4096 ≤ p.2 → ORun c lines ((out, 98304) :: bl) sp pf pv σ' m → Reg1 c.dc m (p.1 + BitVec.ofNat 64 (24 * i), 24) := fun hm hc R ↦ (R.block_reg he (cl hm)).sub (by decide) (by show _ ≤ 24 * _; omega)
  -- The product of `y` and `γ`.
  refine H.goW hp he [(pI.1 + BitVec.ofNat 64 (24 * i), 24)] (slNv (fun _ ↦ 0) (limbN el)) okswC ⟨rfl, trivial⟩ rfl ⟨sub T.mI cI H.run, trivial⟩ (ap_ro (by simp)) ⟨r12, r15, trivial⟩
    (allOf_app ⟨(Y.fws fw).get 5 rfl, fMs _ _ _ Y⟩ (e3o_ok (BitVec.add_zero _) (T0.hI i hi) (nq _ (q := 3) (o := 0) (by decide) (by decide)) (nq _ (q := 3) (o := 1) (by decide) (by decide)) (nq _ (q := 3) (o := 2) (by decide) (by decide))))
    ⟨?_, trivial⟩ (Cfg.allOf_of_forall ((fixE _ _ _ _ _).mp fix)) ⟨frAl_ok he, trivial⟩ ⟨?_, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun s1 H1 W1 ↦ ?_, trivial⟩
  · show (Sym.bin _ _ _ _).eval _ = _
    rw [ev_bin, ev_reg, ev_reg, env_reg, env_reg, rdi, rcx, ProverX64V3Clmul.Trace.add_apply]
    exact off16 _ _
  · dsimp only
    rw [ev_cmp, ev_lit, ev_reg, env_reg, rsi, hcmp (by omega)]
    simp; omega
  obtain ⟨S1, m1, h1⟩ := W1.raw
  simp only [toSwC, Bool.and_eq_true] at h1
  have v12 := vT_sound m1 rfl h1.2
  rw [den_redT _ _ (by decide), den_redT _ _ (by decide), sumE_one, sumE_one, hel] at v12
  have v11 := nrm_lanes m1 h1.1 (List.mem_cons_self ..)
  have fix1 := (fixE _ _ _ _ _).mpr fun p hp ↦ nrm_lanes m1 h1.1 (List.mem_cons_of_mem _ hp)
  have Y1 := Y.trans ((W1.stay he H.run).mono (fun _ h ↦ cl h) (fun _ h ↦ h))
  have B1 := (W1.stay he H.run).bl
  have T1 := T.same Y1.bl
  have r9₁ : reg s1.data .r9 = _ := W1.reg (v := .var 111) (by simp [toSwC]) rfl
  have sm1 : ∀ {r : Reg64} {v : BitVec 64}, (r, Sym.reg r) ∈ toSwC.regs → reg st.data r = v → reg s1.data r = v := fun h hv ↦ W1.sam hv h
  -- The product of `x`, and the sum.
  refine H1.goW hp he [(pB.1 + BitVec.ofNat 64 (24 * i), 24), (pC.1 + BitVec.ofNat 64 (24 * i), 24)] (slNv (vals [0, pB.1, pC.1]) (limbN el)) okswD ⟨rfl, rfl, trivial⟩ rfl ⟨sub T.mB cB H1.run, sub T.mC cC H1.run, trivial⟩ (ap_ro (by simp; omega)) ⟨r9₁, trivial⟩
    (allOf_app (allOf_app (allOf_app (fMs _ _ _ Y1) (e3o_ok (BitVec.add_zero _) (T1.hB i hi) (nq _ (q := 4) (o := 0) (by decide) (by decide)) (nq _ (q := 4) (o := 1) (by decide) (by decide)) (nq _ (q := 4) (o := 2) (by decide) (by decide))))
      (e3o_ok (BitVec.add_zero _) (T1.hC i hi) (nq _ (q := 5) (o := 0) (by decide) (by decide)) (nq _ (q := 5) (o := 1) (by decide) (by decide)) (nq _ (q := 5) (o := 2) (by decide) (by decide)))) ⟨(Y1.fws fw).get 2 rfl, (Y1.fws fw).get 1 rfl, trivial⟩)
    ⟨?_, ?_, trivial⟩ ⟨?_, ?_, Cfg.allOf_of_forall ((fixE _ _ _ _ _).mp fix1)⟩ ⟨frAl_ok he, trivial⟩ trivial ⟨ours0 rfl, trivial⟩ ⟨fun s2 H2 W2 ↦ ?_, trivial⟩
  · show (Sym.bin _ _ _ _).eval _ = _
    rw [ev_bin, ev_var, ev_reg, env_var, env_reg, sm1 (by simp [toSwC, OpenFn.same]) rcx, ProverX64V3Clmul.Trace.add_apply]
    exact off16 _ _
  · show (Sym.bin _ _ _ _).eval _ = _
    rw [ev_bin, ev_var, ev_reg, env_var, env_reg, sm1 (by simp [toSwC, OpenFn.same]) rcx, ProverX64V3Clmul.Trace.add_apply]
    exact off16 _ _
  · refine lanes2 v12 ?_ ?_
    exacts [nq (vals [0, pB.1, pC.1]) (q := 6) (o := 0) (by decide) (by decide), nq (vals [0, pB.1, pC.1]) (q := 6) (o := 1) (by decide) (by decide)]
  · exact v11
  obtain ⟨S2, m2, h2⟩ := W2.raw
  simp only [toSwD, Bool.and_eq_true] at h2
  obtain ⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩ := h2
  have u12 := nrm_lanes m2 g1 (List.mem_cons_self ..)
  have u0 := vT_sound m2 rfl g2
  have u11 := rT_sound m2 rfl g3
  have w11 := vT_sound m2 rfl g4
  have w10 := vT_sound m2 rfl g5
  rw [den_limT _ _ _ (by decide), den_limT _ _ _ (by decide), sumE_one, sumE_one, sumE_one, hel] at u0
  rw [den_limT _ _ _ (by decide), sumE_one, sumE_one, sumE_one, hel] at u11
  rw [den_redT _ _ (by decide), den_redT _ _ (by decide), sumE_one, sumE_one, hel] at w11
  rw [den_coefT _ _ _ (by decide), den_coefT _ _ _ (by decide), sumE_one, sumE_one, hel] at w10
  have fix2 := (fixE _ _ _ _ _).mpr fun p hp ↦ nrm_lanes m2 g1 (List.mem_cons_of_mem _ hp)
  have Y2 := Y1.trans ((W2.stay he H1.run).mono (fun _ h ↦ cl h) (fun _ h ↦ h))
  have B2 := B1.trans (W2.stay he H1.run).bl
  have sm2 : ∀ {r : Reg64} {v : BitVec 64}, (r, Sym.reg r) ∈ toSwC.regs → (r, Sym.reg r) ∈ toSwD.regs → reg st.data r = v → reg s2.data r = v := fun h h' hv ↦ W2.sam (W1.sam hv h) h'
  have rbp2 : reg s2.data .rbp = BitVec.ofNat 64 4096 := W2.sam (W1.reg (v := .lit 4096) (by simp [toSwC]) rfl) (by simp [toSwD, OpenFn.same])
  have hb : (out, 98304) ∈ (out, 98304) :: bl := List.mem_cons_self ..
  have hsl : 24 * i + 24 ≤ 98304 := by omega
  -- The product of the two, and the sum.
  refine H2.goW hp he [(out + BitVec.ofNat 64 (24 * i), 24)] (slNv (vals [c.ps, slP]) (limbN el)) okswE ⟨rfl, trivial⟩ rfl ⟨(H2.run.block_reg he hb).sub (by decide) hsl, trivial⟩ (ap_one _ _)
    ⟨rbp2, u11.trans (nq (vals [c.ps, slP]) (q := 7) (o := 2) (by decide) (by decide)).symm, (sm2 (by simp [toSwC, OpenFn.same]) (by simp [toSwD, OpenFn.same]) r8).trans (nq (vals [c.ps, slP]) (q := 6) (o := 2) (by decide) (by decide)).symm, sm2 (by simp [toSwC, OpenFn.same]) (by simp [toSwD, OpenFn.same]) r13, trivial⟩
    ⟨(Y2.fws fw).get 4 rfl, (Y2.fws fw).get 3 rfl, (Y2.fws fw).get 0 rfl, trivial⟩ ⟨?_, trivial⟩ ⟨u12, ?_, ?_, ?_, Cfg.allOf_of_forall ((fixE _ _ _ _ _).mp fix2)⟩ ⟨frAl_ok he, trivial⟩ trivial
    ⟨fun q hq ↦ .inr ⟨_, hb, inRange_sub (heap1 rfl rfl hq) hsl⟩, fun q hq ↦ .inr ⟨_, hb, inRange_sub (heap1 rfl rfl hq) hsl⟩, trivial⟩ ?ends
  · show (Sym.bin _ _ _ _).eval _ = _
    rw [ev_bin, ev_reg, ev_reg, env_reg, env_reg, sm2 (by simp [toSwC, OpenFn.same]) (by simp [toSwD, OpenFn.same]) rcx, sm2 (by simp [toSwC, OpenFn.same]) (by simp [toSwD, OpenFn.same]) rax, ProverX64V3Clmul.Trace.add_apply]
    exact off16 _ _
  · refine lanes2 u0 ?_ ?_
    exacts [nq (vals [c.ps, slP]) (q := 7) (o := 0) (by decide) (by decide), nq (vals [c.ps, slP]) (q := 7) (o := 1) (by decide) (by decide)]
  · refine lanes2 w11 ?_ ?_
    exacts [nq (vals [c.ps, slP]) (q := 8) (o := 0) (by decide) (by decide), nq (vals [c.ps, slP]) (q := 8) (o := 1) (by decide) (by decide)]
  · refine lanes2 w10 ?_ ?_
    exacts [nq (vals [c.ps, slP]) (q := 8) (o := 2) (by decide) (by decide), nq (vals [c.ps, slP]) (q := 9) (o := 0) (by decide) (by decide)]
  have hnw : NoWrap out 98304 := (H2.run.block_reg he hb).2.2.1
  have e1 : sw1.eval (VEnv s2.data c.dc [(out + BitVec.ofNat 64 (24 * i), 24)] [] (slNv (vals [c.ps, slP]) (limbN el))) = BitVec.ofNat 64 (i + 1) := by
    unfold sw1
    rw [ev_bin, ev_reg, env_reg, sm2 (by simp [toSwC, OpenFn.same]) (by simp [toSwD, OpenFn.same]) rsi, ev_lit]
    exact ProverX64V3Clmul.Trace.add_ofNat_apply _ _
  have key : ∀ {T : To} {t : Bool} {s3 : MachineState}, T.hp = [(1, [(0, 24)])] → T.conds = [(.not (.cmp .eq .W64 (.lit 4096) sw1), t)] → (∀ S, T.more S = true → swOut S = true) →
      Went k c lines ((out, 98304) :: bl) sp pf pv σ (VEnv s2.data c.dc [(out + BitVec.ofNat 64 (24 * i), 24)] [] (slNv (vals [c.ps, slP]) (limbN el))) T s2 s3 →
        t = !decide (4096 = i + 1) ∧ EsF s3.data.dmem out (i + 1) (swF x y g I B C) ∧ Stay c bl ((0, 16) :: T.fr) s2.data.dmem s3.data.dmem := fun {T t s3} hT hC hM W ↦ by
    refine ⟨?_, fun j hj ↦ ?_, stay_of he H2.run W.lst (fun _ h ↦ h) (fun _ h ↦ cl h) fun b hb' q hq ↦ ⟨id, fun h ↦ H2.run.head_off he hb' hq (inRange_sub (heap1 hT rfl h) hsl)⟩⟩
    · have := W.conds (.not (.cmp .eq .W64 (.lit 4096) sw1), t) (by rw [hC]; exact List.mem_singleton_self _)
      dsimp only at this
      rw [← this, ev_not, ev_cmp, e1, ev_lit, hcmp (by omega)]
    · rcases Nat.lt_or_ge j i with h | h
      · refine eAt_move ((new.same B2 hb (by omega)) j h) fun t ht ↦ ?_
        rw [Prove.add_add_ofNat]
        unfold NoWrap at hnw
        exact H2.run.block_keep he hb W.lst (inRange_of_lt _ (by show _ < 98304; omega)) id fun h ↦ not_part (o := 24 * i) (k := 24) (.inl (by omega)) (by omega) (by omega) (heap1 hT rfl h)
      · obtain rfl : j = i := by omega
        have wd : ∀ q < 3, WordAt s3.data.dmem (out + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 (8 * q)) 8 (limb (lE (swF x y g I B C j)) q).toNat := fun q hq ↦ by
          obtain ⟨S3, m3, h3⟩ := W.raw
          have h := List.all_eq_true.mp (hM S3 h3) q (List.mem_range.mpr hq)
          split at h
          · next w _ =>
            rw [Bool.and_eq_true, Bool.and_eq_true] at h
            have e := hasL_sound (env := VEnv s2.data c.dc [(out + BitVec.ofNat 64 (24 * j), 24)] [] (slNv (vals [c.ps, slP]) (limbN el))) (f := vals [c.ps, slP]) (b := limbN el) rfl h.2
            rw [hel, den_swT _ _ _ _ _ _ hq, swF_eq] at e
            rw [← e, ← hel]
            exact ProverX64V3Clmul.Trace.wordAt_of_bytesAt (m3.bytesAt_write (r := 1) (b := out + BitVec.ofNat 64 (24 * j)) (sz := 24) rfl (by omega) (wroteAt_get h.1.2))
          · cases h
        exact eAt_of3 (wd 0 (by decide)) (wd 1 (by decide)) (wd 2 (by decide))
  refine ⟨fun s3 H3 W3 ↦ .done _ (.inl ?_), fun s3 H3 W3 ↦ .done _ (.inr ?_), trivial⟩
  · obtain ⟨a1, a2, a3⟩ := key (T := toSwE) rfl rfl (fun S h ↦ (Bool.and_eq_true_iff.mp h).2) W3
    have hne : ¬4096 = i + 1 := by simpa using a1
    obtain ⟨S3, m3, h3⟩ := W3.raw
    have h3 := (Bool.and_eq_true_iff.mp (show (nrm [] swV S3 && swOut S3) = true from h3)).1
    refine ⟨by omega, H3, Y2.trans a3, W3.sam (sm2 (by simp [toSwC, OpenFn.same]) (by simp [toSwD, OpenFn.same]) rax) (by simp [toSwE, OpenFn.same]), W3.reg (v := .bin .add .W64 (.lit 24) (.reg .rcx)) (by simp [toSwE]) ?_,
      W3.sam (sm2 (by simp [toSwC, OpenFn.same]) (by simp [toSwD, OpenFn.same]) rdi) (by simp [toSwE, OpenFn.same]), W3.reg (v := sw1) (by simp [toSwE]) e1, W3.reg (v := .var 120) (by simp [toSwE]) (nq (vals [c.ps, slP]) (q := 6) (o := 2) (by decide) (by decide)),
      W3.reg (v := .lit 4096) (by simp [toSwE]) rfl, W3.reg (v := .lit 4096) (by simp [toSwE]) rfl, W3.reg (v := .lit 4096) (by simp [toSwE]) rfl, (fixE _ _ _ _ _).mpr fun p hp ↦ nrm_lanes m3 h3 hp, a2⟩
    rw [ev_bin, ev_lit, ev_reg, env_reg, sm2 (by simp [toSwC, OpenFn.same]) (by simp [toSwD, OpenFn.same]) rcx, ProverX64V3Clmul.Trace.add_ofNat_apply]
    congr 1; omega
  · obtain ⟨a1, a2, a3⟩ := key (T := toSwF) rfl rfl (fun S h ↦ h) W3
    have he' : 4096 = i + 1 := by simpa using a1
    refine ⟨he'.symm, H3, (Y2.cover).trans a3.cover, W3.sam (sm2 (by simp [toSwC, OpenFn.same]) (by simp [toSwD, OpenFn.same]) rax) (by simp [toSwF, OpenFn.same]), W3.reg (v := .lit 4096) (by simp [toSwF]) rfl, W3.reg (v := .lit 4096) (by simp [toSwF]) rfl, W3.reg (v := .lit 4096) (by simp [toSwF]) rfl,
      W3.reg (v := .var 1) (by simp [toSwF]) rfl, W3.fws [(104, .lit 0, 0#64), (112, .lit 8, 8#64), (120, .lit 0, 0#64), (408, .bin .add .W64 (.var 0) (.lit 8), c.ps + 8#64)] (by simp [toSwF]) ⟨rfl, rfl, rfl, ?_, trivial⟩, by rw [← he'] at a2; exact a2⟩
    exact ProverX64V3Clmul.Trace.add_apply _ _

/-- **The loop**, from `i` weights on. -/
theorem wt_loop (hp : Placed openCode k) (he : OEntry c) (T : SwTabs bl pI pB pC I B C s.data.dmem) (fM : ∀ p ∈ swM, WordAt s.data.dmem (c.l + BitVec.ofNat 64 p.1) 8 (p.2.eval (swR c s.data x y g)).toNat)
    (fw : FWs c s.data.dmem [(24, slP), (56, pC.1), (144, pB.1), (376, c.ps), (408, 4096#64), (664, 4096#64)]) : ∀ (m i : Nat), m + 1 + i = 4096 → ∀ {st : MachineState}, SwIn k c lines bl sp pf pv σ out pI.1 x y g (swF x y g I B C) s i st →
      Eventually (step1 Host.exe) (SwEnd k c lines bl sp pf pv σ out slP (swF x y g I B C) s) st := by
  intro m
  induction m with
  | zero =>
    intro i hi st Q
    refine (wt_entry hp he T fM fw (by omega) Q).mono fun st' h ↦ h.elim (fun h ↦ absurd h.1 (by omega)) fun h ↦ h.2
  | succ m ih =>
    intro i hi st Q
    exact (wt_entry hp he T fM fw (by omega) Q).bind fun st' h ↦ h.elim (fun h ↦ ih (i + 1) (by omega) h.2) fun h ↦ absurd h.1 (by omega)

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.wt_loop
