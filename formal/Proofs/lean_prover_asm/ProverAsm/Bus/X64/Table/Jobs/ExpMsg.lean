module

public import ProverAsm.Bus.X64.Table.Jobs.ExpGather
public import ProverAsm.Bus.X64.Table.Jobs.ExpTabs
import ProverAsm.Heavy

/-!
# The job of `table_sumcheck::expand`: a block's message

`zero_step` clears the three sums, `grp_stepX` adds one group's three mixed products, and `grp_loopX` all groups'. `tail_stepX` multiplies the reduced sums by `eqr`'s elements into the worker's
accumulators.
-/

namespace ProverAsm.Bus.X64.Table.Exp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.FieldE ProverAsm.Runtime
open ProverAsm.Statement.Commit (off)
open ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.KeccakGkr.RowsSums (Term den addT coefT prodT limb limbN coef half half_xor half_clmul den_addT den_prodT den_coefT xorN sumE limb_add den_append)
open ProverAsm.Bus.X64.Table.Fold
open ProverAsm.Bus.X64.Table.Ent (valTab liftF mixU offs Cst tab4)
open ProverX64V3Clmul.Bus

@[expose] public section

/-- One block's message: the vectors of both halves, the used columns' values in both, and the groups. -/
structure Bk where
  form : BitVec 64
  gP : BitVec 64
  lo : BitVec 64
  hi : BitVec 64
  kL : BitVec 64
  kH : BitVec 64
  m : Nat
  n : Nat
  col : Nat → Nat
  fa : Nat → Nat → F192
  fb : Nat → Nat → F192
  ka : Nat → Nat → BitVec 64
  kb : Nat → Nat → BitVec 64

/-- A block's width. -/
def Bk.w (y : Bk) : Nat := 1 + 2 * y.m

structure BkMem (x : Cx) (y : Bk) (d : DataMem) : Prop where
  oF : Obj x (off y.form 32) 16
  f0 : WAt x.m0.dmem (off y.form 32) 0 y.gP
  f8 : WAt x.m0.dmem (off y.form 32) 8 (BitVec.ofNat 64 y.m)
  grp : ∀ g < y.m, Obj x (off y.gP (32 * g)) 8 ∧ WAt x.m0.dmem (off y.gP (32 * g)) 0 (BitVec.ofNat 64 (y.col g)) ∧ y.col g < y.n
  oL : WObj x y.lo (192 * y.w)
  oH : WObj x y.hi (192 * y.w)
  aL : y.lo.toNat % 32 = 0
  aH : y.hi.toNat % 32 = 0
  oK : WObj x y.kL (64 * y.n)
  oK' : WObj x y.kH (64 * y.n)
  aK : y.kL.toNat % 32 = 0
  aK' : y.kH.toNat % 32 = 0
  ap : Apart y.lo (192 * y.w) y.hi (192 * y.w)
  ak : Apart y.kL (64 * y.n) y.kH (64 * y.n)
  lk : Apart y.lo (192 * y.w) y.kL (64 * y.n)
  lk' : Apart y.lo (192 * y.w) y.kH (64 * y.n)
  hk : Apart y.hi (192 * y.w) y.kL (64 * y.n)
  hk' : Apart y.hi (192 * y.w) y.kH (64 * y.n)
  va : ∀ c < y.w, VecW d (off y.lo (192 * c)) (y.fa c)
  vb : ∀ c < y.w, VecW d (off y.hi (192 * c)) (y.fb c)
  ka : ∀ g < y.m, ValW d (off y.kL (64 * y.col g)) (y.ka (y.col g))
  kb : ∀ g < y.m, ValW d (off y.kH (64 * y.col g)) (y.kb (y.col g))
  nLt : y.n < 2 ^ 52

/-- The sums' terms. -/
def tP (y : Bk) (g : Nat) : Nat → F192Unreduced := mixU (y.fa (2 + 2 * g)) (y.ka (y.col g))
def tR (y : Bk) (g : Nat) : Nat → F192Unreduced := mixU (y.fb (2 + 2 * g)) (y.kb (y.col g))
def tS (y : Bk) (g : Nat) : Nat → F192Unreduced := mixU (fun l ↦ (y.fa (2 + 2 * g) l).add (y.fb (2 + 2 * g) l)) fun l ↦ y.ka (y.col g) l ^^^ y.kb (y.col g) l

end

public section

theorem locX_ok : (∀ l < 8, ∀ c < 3, ∀ g, frOk 1912 (locP l c g) = true) ∧ (∀ l < 8, ∀ c < 3, ∀ g, frOk 1912 (locR l c g) = true) ∧ (∀ l < 8, ∀ c < 3, ∀ g, frOk 1912 (locS l c g) = true) := by decide +kernel

theorem apart_symm {a b : BitVec 64} {n m : Nat} (h : Apart a n b m) : Apart b m a n := by unfold Apart at *; omega

/-- A mixed product's half word, from its names. -/
theorem den_mix {b : Nat → BitVec 64} {p q : List Nat} {w : Nat → F192} {v : Nat → BitVec 64} {l c : Nat} (hc : c < 3) (h1 : xorN b p = limb (w l) c) (h2 : xorN b q = v l) (h : Bool) :
    den b (prodT h p q) = half h (coef (mixU w v l) c) := by
  rw [den_prodT, mixU, mulBaseUnreduced_eq, h1, h2, ← half_clmul]
  congr 1
  interval_cases c <;> simp [limb, coef]

theorem nm_limb {el : Nat → F192} {i l c : Nat} {f : Nat → F192} (h : el i = f l) (hc : c < 3) : limbN el (3 * i + c) = limb (f l) c := by
  unfold limbN
  rw [show (3 * i + c) / 3 = i by omega, show (3 * i + c) % 3 = c by omega, h]

variable [Host] {x : Cx} {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {st : MachineState}

/-- **A stretch without a branch**, with the table that it finds. -/
theorem PSt.toA (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed Closure6Closure0Closure1.code k) {p : Ph} {bs : List (BitVec 64 × Nat)} (hr : Rgs x p bs) (h : Good x) {i : Nat}
    {vl vl' : List RegMm} {b : Nat → BitVec 64} {tab T1 : Tab} (s : PSt p bs k i st.data vl b tab st) {j : Nat} {ch : List Reg64} {regs : List (Reg64 × Sym)} {mem : List (Loc × Sym)} {cand : List Loc}
    {vc : List (RegMm × List Nat)} (hvc : ∀ q ∈ vc, ∀ j < 8, lane64 (st.data.zmms.get512 q.1) j = BitVec.ofNat 64 (q.2.getD j 0)) (hc : goesA p vc vl vl' i j ch regs mem cand tab = some T1) {L : List (Nat × Nat)}
    (hl : ∀ q ∈ p.lim, q.1 = 0 → q.2 ∈ L)
    {W : BitVec 64 → Prop} (hW : ∀ q ∈ p.lim, 0 < q.1 → ∀ a n, bs[q.1]? = some (a, n) → ∀ u, a.toNat + q.2.1 ≤ u.toNat → u.toNat < a.toNat + q.2.2 → W u) {R : MachineState → Prop}
    (cont : ∀ st', Did x (Host.addrOf (k + j)) ch L W st st' → (∀ q ∈ regs, reg st'.data q.1 = q.2.eval (p.env bs st.data)) →
      (∀ q ∈ mem, p.at bs st'.data q.1 = q.2.eval (p.env bs st.data)) → Hi st'.data vl' → (∀ e ∈ T1, p.at bs st'.data e.1 = den b e.2) → Eventually tr R st') : Eventually tr R st := by
  unfold goesA at hc
  split at hc
  · rename_i S j' hw
    split at hc
    · rename_i h1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨⟨⟨⟨⟨rfl, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h1
      cases hc
      rw [List.all_eq_true] at h4 h5 h6
      have hm0 : Match (p.env bs st.data) (Ph.SC p vc vl) st.data := { s.m with
        vregs := fun r ls hl ↦ by
          have hl : vlookup r (vc.map (fun q ↦ (q.1, q.2.map .lit)) ++ (p.S vl).vregs) = some ls := hl
          rcases vlookup_append hl with hl | hl
          · obtain ⟨q, hq, he⟩ := List.mem_map.1 (vlookup_mem hl)
            cases he
            intro t ht
            simp only [AvxWidth.bits] at ht
            rw [hvc q hq t (by omega)]
            unfold vlaneAt
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
            cases q.2[t]? <;> rfl
          · exact s.m.vregs r ls hl }
      have hin := hr.inB h
      refine walk_thenR (fun s P h ↦ .single (hlift s P h)) hpl hw s.wf ⟨trivial, trivial⟩ (fun r a n hb j hj ↦ (hin r a n hb j hj).1) (fun r a n hb hr j hj ↦ (hin r a n hb j hj).2 hr) s.pc hm0 ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
      have D := leaf_did hr h s hm h2 h3 hl hW
      rw [show st'.pc = _ from hpc] at D
      refine cont st' D (fun q hq ↦ hm.regs _ _ (of_decide_eq_true (h4 q hq))) (fun q hq ↦ s.sym_eq hm (of_decide_eq_true (h5 q hq))) (fun r hr' t h8 h9 ↦ ?_) fun e he ↦ ?_
      · have := h6 r hr'
        split at this
        · rename_i ls hls
          have hlen := of_decide_eq_true this
          rw [hm.vregs r ls hls t (by simp only [AvxWidth.bits]; omega)]
          unfold vlaneAt
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
          rfl
        · cases this
      · obtain ⟨l, -, hl⟩ := List.mem_filterMap.1 he
        obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hl
        obtain ⟨u, h10, h11⟩ := Option.bind_eq_some_iff.1 ht
        rw [s.sym_eq hm h10]
        exact nfA_sound (fun g l hl ↦ s.tab _ (mem_lookup hl)) h11
    · cases hc
  · cases hc

theorem AtX.al0 {i : Nat} (h : AtX x k i st) {p : Ph} {rest : List (BitVec 64 × Nat)} : ((alignFact 0 32).1.eval (p.env (fr x rest) st.data)).toNat < (alignFact 0 32).2 := align32 (bs := fr x rest) rfl h.al

/-- The groups' loop between two groups, from the message's start `s0` on. -/
structure GmSt (x : Cx) (k : Nat) (y : Bk) (s0 : MachineState) (i g : Nat) (st : MachineState) : Prop where
  D : Did x (Host.addrOf (k + i)) [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] sumL (fun _ ↦ False) s0 st
  hi : Hi st.data vS
  sP : SumF x st.data locP (accU (tP y) g)
  sR : SumF x st.data locR (accU (tR y) g)
  sS : SumF x st.data locS (accU (tS y) g)
  r8 : reg st.data .r8 = BitVec.ofNat 64 y.w
  ctl : i = 414 → g < y.m ∧ reg st.data .rcx = BitVec.ofNat 64 (32 * y.m) ∧ reg st.data .rdx = y.gP ∧ reg st.data .rdi = BitVec.ofNat 64 (2 + 2 * g) ∧ reg st.data .r10 = BitVec.ofNat 64 (32 * g) ∧
    reg st.data .r9 = BitVec.ofNat 64 (384 * g) ∧ reg st.data .rsi = BitVec.ofNat 64 y.n ∧ reg st.data .r11 = BitVec.ofNat 64 y.n

/-- **The sums are cleared.** -/
theorem zero_step (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed Closure6Closure0Closure1.code k) {y : Bk} (A : AtX x k 363 st) (M : BkMem x y st.data.dmem)
    (hR : ∀ a, x.R a → st.data.dmem.get? a = x.m0.dmem.get? a) (f168 : FV x st.data 168 y.form) (f56 : FV x st.data 56 (BitVec.ofNat 64 y.w)) (f1152 : FV x st.data 1152 (BitVec.ofNat 64 y.n))
    (f992 : FV x st.data 992 (BitVec.ofNat 64 y.n)) (hm : 32 * y.m < 2 ^ 64) {R : MachineState → Prop} (cont : ∀ st', GmSt x k y st (if y.m = 0 then 641 else 414) 0 st' → Eventually tr R st') : Eventually tr R st := by
  have hg := A.good
  have hf := A.fsz
  let rest : List (BitVec 64 × Nat) := [(off y.form 32, 16)]
  have hr : Rgs x pz (fr x rest) := by
    obtain ⟨a, b, c⟩ := ro_all (x := x) (p := pz) (rest := rest) rfl (by simp only [rest, List.mem_cons, List.not_mem_nil, or_false, forall_eq]; exact M.oF)
    exact A.rgs a b c
  have hwf := hr.wf hg A.kept
  have lf : ∀ {o : Nat} {v : BitVec 64}, FV x st.data o v → o ≤ 1880 → (Sym.load 0 (32 + o) 8).eval (pz.env (fr x rest) st.data) = v := fun h1 h2 ↦ fv_eval A hr h1 h2
  have g0 : (Sym.load 1 0 8).eval (pz.env (fr x rest) st.data) = y.gP := rd_load hwf (r := 1) (n := 16) rfl M.oF hR M.f0 (by decide)
  have g8 : (Sym.load 1 8 8).eval (pz.env (fr x rest) st.data) = BitVec.ofNat 64 y.m := rd_load hwf (r := 1) (n := 16) rfl M.oF hR M.f8 (by decide)
  have e168 : (Sym.load 0 200 8).eval (pz.env (fr x rest) st.data) = y.form := lf (o := 168) f168 (by decide)
  have e56 : (Sym.load 0 88 8).eval (pz.env (fr x rest) st.data) = BitVec.ofNat 64 y.w := lf (o := 56) f56 (by decide)
  have e1152 : (Sym.load 0 1184 8).eval (pz.env (fr x rest) st.data) = BitVec.ofNat 64 y.n := lf (o := 1152) f1152 (by decide)
  have e992 : (Sym.load 0 1024 8).eval (pz.env (fr x rest) st.data) = BitVec.ofNat 64 y.n := lf (o := 992) f992 (by decide)
  have s0 : PSt pz (fr x rest) k 363 st.data [] (fun _ ↦ 0) [] st := by
    refine hr.start hg A.kept A.pc ⟨rfl, rfl, trivial⟩ (fun _ hm ↦ by cases hm) ?_ ?_ ?_ (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm)
    · simp only [pz, List.mem_singleton, forall_eq]
      exact A.rsp.trans (rsp_x x)
    · simp only [pz, List.mem_singleton, forall_eq]
      exact A.al0
    · simp only [pz, List.mem_singleton, forall_eq]
      refine e168.trans ?_
      show _ = off y.form 32 + BitVec.ofInt 64 (-32)
      unfold off
      rw [BitVec.add_assoc]
      exact (BitVec.add_zero _).symm
  have ok := zeroX_ok
  rw [Bool.and_eq_true] at ok
  have ok : zeroX (if y.m = 0 then 641 else 414) (decide (y.m = 0)) = true := by
    by_cases h0 : y.m = 0
    · simp only [h0, ite_true, decide_true]; exact ok.2
    · simp only [h0, ite_false, decide_false]; exact ok.1
  refine PSt.toX (vc := []) (L := sumL) (W := fun _ ↦ False) hlift hpl hr hg s0 (by simp) ok ?_ (by decide) (fun q hq h0 ↦ absurd h0 ((show ∀ q ∈ pz.lim, ¬ 0 < q.1 by decide) q hq)) fun s1 d1 r1 _ hi1 t1 ↦ ?_
  · intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    rw [zeroB, eval_test, g8]
    by_cases h0 : y.m = 0
    · simp [h0]
    · rw [decide_eq_false (fun h ↦ h0 (by have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this))]
      simp [h0]
  have wf1 := hr.wf hg (A.kept.trans d1.kept)
  have hl := locX_ok
  rw [← hf] at hl
  have z : ∀ l c (h : Bool), (0 : BitVec 64) = half h (coef ((⟨0, 0, 0⟩ : F192Unreduced)) c) := fun l c h ↦ (zeroU_half l c h).symm
  refine cont s1 ⟨d1, hi1, .of_tab hr wf1 hl.1 (fun e he ↦ t1 e (List.mem_append_left _ (List.mem_append_left _ he))) fun l _ c _ h ↦ z l c h, .of_tab hr wf1 hl.2.1 (fun e he ↦ t1 e (List.mem_append_left _ (List.mem_append_right _ he))) fun l _ c _ h ↦ z l c h,
    .of_tab hr wf1 hl.2.2 (fun e he ↦ t1 e (List.mem_append_right _ he)) fun l _ c _ h ↦ z l c h, (r1 (.r8, .load 0 88 8) (by simp)).trans e56, fun hi ↦ ?_⟩
  have h0 : y.m ≠ 0 := fun h ↦ by rw [ite_eq_left h] at hi; cases hi
  rw [decide_eq_false h0] at r1
  exact ⟨by omega, (r1 (.rcx, .bin .shl .W64 (.load 1 8 8) (.lit 5)) (by simp)).trans ((ev_shl (j := 5) g8 (by decide)).trans (congrArg (BitVec.ofNat 64) (by omega))), (r1 (.rdx, .load 1 0 8) (by simp)).trans g0, r1 (.rdi, .lit 2) (by simp), r1 (.r10, .lit 0) (by simp),
    r1 (.r9, .lit 0) (by simp), (r1 (.rsi, .load 0 1184 8) (by simp)).trans e1152, (r1 (.r11, .load 0 1024 8) (by simp)).trans e992⟩

/-- **One group.** -/
theorem grp_stepX (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed Closure6Closure0Closure1.code k) {y : Bk} {s0 : MachineState} (A0 : AtX x k 363 s0) (M : BkMem x y s0.data.dmem)
    (hR : ∀ a, x.R a → s0.data.dmem.get? a = x.m0.dmem.get? a) (h12 : reg s0.data .r12 = off y.hi 544) (h13 : reg s0.data .r13 = off y.lo 544) (hbx : reg s0.data .rbx = y.kL) (h15 : reg s0.data .r15 = y.kH) {g : Nat}
    (G : GmSt x k y s0 414 g st) {R : MachineState → Prop} (cont : ∀ st', GmSt x k y s0 (if g + 1 = y.m then 641 else 414) (g + 1) st' → Eventually tr R st') : Eventually tr R st := by
  obtain ⟨hgm, hcx, hdx, hdi, h10, h9, hsi, h11⟩ := G.ctl rfl
  have A : AtX x k 414 st := A0.next G.D (by simp)
  have hg := A.good
  have hf := A.fsz
  have hL : ∀ q ∈ sumL, q.2 ≤ x.fsz + 8 := by rw [hf]; decide
  have hF : ∀ a : BitVec 64, False → x.O a := fun _ h ↦ h.elim
  have R1 : ∀ a, x.R a → st.data.dmem.get? a = x.m0.dmem.get? a := fun a ha ↦ (G.D.read hg hL hF ha).trans (hR a ha)
  have own : ∀ a, x.O a → st.data.dmem.get? a = s0.data.dmem.get? a := fun a ha ↦ G.D.own hg hL ha fun h ↦ h
  obtain ⟨oG, wG, hc⟩ := M.grp g hgm
  have hw : 2 + 2 * g < y.w := by unfold Bk.w; omega
  have wl : 192 * y.w ≤ 2 ^ 64 := by have := M.oL.1; unfold NoWrap at this; omega
  have nl := M.nLt
  generalize hcd : y.col g = c at wG hc
  have pL := M.oL.part (o := 192 * (2 + 2 * g)) (m := 192) (by decide) (by omega)
  have pH := M.oH.part (o := 192 * (2 + 2 * g)) (m := 192) (by decide) (by omega)
  have pK := M.oK.part (o := 64 * c) (m := 64) (by decide) (by omega)
  have pK' := M.oK'.part (o := 64 * c) (m := 64) (by decide) (by omega)
  have sub : ∀ {a b : BitVec 64} {n o m' n' o' m'' : Nat}, WObj x a n → WObj x b n' → Apart a n b n' → 0 < m' → 0 < m'' → o + m' ≤ n → o' + m'' ≤ n' → Apart (off a o) m' (off b o') m'' := fun {a b n o m' n' o' m''} ha hb h h1 h2 h3 h4 ↦ by
    have e1 : (off a o).toNat = a.toNat + o := ProverX64V3Clmul.KeccakGkr.StepSums.toNat_off ha.1 (by omega)
    have e2 : (off b o').toNat = b.toNat + o' := ProverX64V3Clmul.KeccakGkr.StepSums.toNat_off hb.1 (by omega)
    unfold Apart at h ⊢
    rw [e1, e2]
    omega
  let rest : List (BitVec 64 × Nat) := [(off y.lo (192 * (2 + 2 * g)), 192), (off y.hi (192 * (2 + 2 * g)), 192), (off y.kL (64 * c), 64), (off y.kH (64 * c), 64), (off y.gP (32 * g), 8)]
  have hr : Rgs x pg (fr x rest) := by
    have h5 : ∀ r < 5, r + 1 ∉ pg.ro → r < 4 := by decide
    have a1 := sub M.oL M.oH M.ap (o := 192 * (2 + 2 * g)) (o' := 192 * (2 + 2 * g)) (m' := 192) (m'' := 192) (by decide) (by decide) (by omega) (by omega)
    have a2 := sub M.oL M.oK M.lk (o := 192 * (2 + 2 * g)) (o' := 64 * c) (m' := 192) (m'' := 64) (by decide) (by decide) (by omega) (by omega)
    have a3 := sub M.oL M.oK' M.lk' (o := 192 * (2 + 2 * g)) (o' := 64 * c) (m' := 192) (m'' := 64) (by decide) (by decide) (by omega) (by omega)
    have a4 := sub M.oH M.oK M.hk (o := 192 * (2 + 2 * g)) (o' := 64 * c) (m' := 192) (m'' := 64) (by decide) (by decide) (by omega) (by omega)
    have a5 := sub M.oH M.oK' M.hk' (o := 192 * (2 + 2 * g)) (o' := 64 * c) (m' := 192) (m'' := 64) (by decide) (by decide) (by omega) (by omega)
    have a6 := sub M.oK M.oK' M.ak (o := 64 * c) (o' := 64 * c) (m' := 64) (m'' := 64) (by decide) (by decide) (by omega) (by omega)
    refine rgs_ap (F := 1912) A.fsz (by decide) (fun r a n hb ↦ ?_) fun r a n r' a' n' hb hb' hne h h' ↦ ?_
    · have hi : r < 5 := (List.getElem?_eq_some_iff.1 hb).1
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · obtain rfl : r = 4 := by
          have : ∀ r < 5, r + 1 ∈ pg.ro → r = 4 := by decide
          exact this r hi h
        cases hb
        exact oG
      · have := h5 r hi h
        interval_cases r <;> cases hb <;> assumption
    · have hi := h5 r (List.getElem?_eq_some_iff.1 hb).1 h
      have hi' := h5 r' (List.getElem?_eq_some_iff.1 hb').1 h'
      interval_cases r <;> interval_cases r' <;> first | exact absurd rfl hne | (cases hb; cases hb'; first | assumption | exact apart_symm (by assumption))
  have hwf := hr.wf hg A.kept
  let env := pg.env (fr x rest) st.data
  have lc : (Sym.load 5 0 8).eval env = BitVec.ofNat 64 c := rd_load hwf (r := 5) (n := 8) rfl oG R1 wG (by decide)
  have o0 : ∀ a : BitVec 64, off a 0 = a := fun a ↦ BitVec.add_zero a
  have g0 : ∀ {r}, r ∉ [Reg64.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] → st.data.regs.get64 r = s0.data.regs.get64 r := fun hr ↦ G.D.regs _ hr
  let uP := accU (tP y) g; let uR := accU (tR y) g; let uS := accU (tS y) g
  let fs : List (Nat → F192) := [y.fa (2 + 2 * g), y.fb (2 + 2 * g), liftF (y.ka c), liftF (y.kb c), fun l ↦ wE false (uP l), fun l ↦ wE true (uP l), fun l ↦ wE false (uR l), fun l ↦ wE true (uR l), fun l ↦ wE false (uS l), fun l ↦ wE true (uS l)]
  have e0 : ∀ l < 8, elOf fs l = y.fa (2 + 2 * g) l := fun l hl ↦ by have := elOf_at fs 0 hl; rwa [Nat.mul_zero, Nat.zero_add] at this
  have e1 : ∀ l < 8, elOf fs (8 + l) = y.fb (2 + 2 * g) l := fun l hl ↦ elOf_at fs 1 hl
  have e2 : ∀ l < 8, elOf fs (16 + l) = liftF (y.ka c) l := fun l hl ↦ elOf_at fs 2 hl
  have e3 : ∀ l < 8, elOf fs (24 + l) = liftF (y.kb c) l := fun l hl ↦ elOf_at fs 3 hl
  have dP : ∀ l < 8, ∀ c < 3, ∀ h, den (limbN (elOf fs)) (prodN 32 l c h) = half h (coef (uP l) c) := fun l hl c hc h ↦ den_prodN (a := 4) rfl rfl hl hc h
  have dR : ∀ l < 8, ∀ c < 3, ∀ h, den (limbN (elOf fs)) (prodN 48 l c h) = half h (coef (uR l) c) := fun l hl c hc h ↦ den_prodN (a := 6) rfl rfl hl hc h
  have dS : ∀ l < 8, ∀ c < 3, ∀ h, den (limbN (elOf fs)) (prodN 64 l c h) = half h (coef (uS l) c) := fun l hl c hc h ↦ den_prodN (a := 8) rfl rfl hl hc h
  have hl := locX_ok
  rw [← hf] at hl
  have kv : ∀ {a : BitVec 64} {v : Nat → BitVec 64}, WObj x a 64 → ValW s0.data.dmem a v → ValW st.data.dmem a v := fun ho h ↦ h.agree fun i hi ↦ own _ (ho.2.2 i hi)
  have vv : ∀ {a : BitVec 64} {f : Nat → F192}, WObj x a 192 → VecW s0.data.dmem a f → VecW st.data.dmem (off a 0) f := fun ho h ↦ by
    rw [o0]; exact h.of_agree fun i hi ↦ own _ (ho.2.2 i hi)
  have hS : PSt pg (fr x rest) k 414 st.data vS (limbN (elOf fs)) grpX0 st := by
    refine hr.start hg A.kept A.pc ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (fun _ hm ↦ by cases hm) ?_ ?_ ?_ (fun _ hm ↦ by cases hm) G.hi ?_
    · simp only [pg, List.mem_singleton, forall_eq]
      exact A.rsp.trans (rsp_x x)
    · simp only [pg, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨A.al0, align32 rfl (off_al M.oL.1 hw M.aL), align32 rfl (off_al M.oH.1 hw M.aH), align32 rfl ?_, align32 rfl ?_⟩
      · rw [ProverX64V3Clmul.KeccakGkr.StepSums.toNat_off M.oK.1 (by omega)]; have := M.aK; omega
      · rw [ProverX64V3Clmul.KeccakGkr.StepSums.toNat_off M.oK'.1 (by omega)]; have := M.aK'; omega
    · simp only [pg, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      have ev : ∀ {a b : BitVec 64} {r r' : Reg64}, reg st.data r = a → reg st.data r' = b → (Sym.bin .add .W64 (.reg r) (.reg r')).eval env = a + b := fun h1 h2 ↦ by
        show BinOp.apply .add .W64 (reg st.data _) (reg st.data _) = _
        simp only [BinOp.apply, low_W64, ext_W64, h1, h2]
      have eo : ∀ a : BitVec 64, off a 544 + BitVec.ofNat 64 (384 * g) = off a (192 * (2 + 2 * g)) + BitVec.ofInt 64 160 := fun a ↦ by
        show off (off a _) _ = off (off a _) 160
        rw [offs, offs]
        congr 1
        omega
      have ek : ∀ {r : Reg64} {a : BitVec 64}, reg st.data r = a → (Sym.bin .add .W64 (.reg r) colS).eval env = off a (64 * c) + BitVec.ofInt 64 0 := fun {r a} h ↦ by
        refine (congrArg₂ (BinOp.apply .add .W64) (show (Sym.reg r).eval env = _ from h) (ev_shl (j := 6) lc (by decide))).trans ?_
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [Nat.mul_comm c]
        exact (BitVec.add_zero _).symm
      exact ⟨(ev ((g0 (by simp)).trans h13) h9).trans (eo _), (ev ((g0 (by simp)).trans h12) h9).trans (eo _), ek ((g0 (by simp)).trans hbx), ek ((g0 (by simp)).trans h15), (ev hdx h10).trans (BitVec.add_zero _).symm⟩
    · intro e he
      simp only [grpX0, List.mem_append] at he
      rcases he with (((((he | he) | he) | he) | he) | he) | he
      · exact vec_tab hwf (r := 1) (n := 192) rfl (by decide) (vv pL (M.va _ hw)) e0 e he
      · exact vec_tab hwf (r := 2) (n := 192) rfl (by decide) (vv pH (M.vb _ hw)) e1 e he
      · exact val_tab hwf (r := 3) (n := 64) rfl (by decide) (kv pK (hcd ▸ M.ka g hgm)) e2 e he
      · exact val_tab hwf (r := 4) (n := 64) rfl (by decide) (kv pK' (hcd ▸ M.kb g hgm)) e3 e he
      · exact G.sP.tab hr hwf hl.1 dP e he
      · exact G.sR.tab hr hwf hl.2.1 dR e he
      · exact G.sS.tab hr hwf hl.2.2 dS e he
  have e10 : incG.eval env = BitVec.ofNat 64 (32 * (g + 1)) := (ev_add (ev_lit 32) (show (Sym.reg .r10).eval env = _ from h10)).trans (congrArg (BitVec.ofNat 64) (by omega))
  have ml : 384 * y.m < 2 ^ 64 := by unfold Bk.w at wl; omega
  have cz : (SBool.not (.cmp .eq .W64 (.reg .rcx) incG)).eval env = !decide (y.m = g + 1) := by
    rw [ev_not, ev_eq (show (Sym.reg .rcx).eval env = _ from hcx) e10 (by omega) (by omega)]
    congr 1
    exact decide_eq_decide.2 (by omega)
  have ok := grpX_ok
  rw [Bool.and_eq_true] at ok
  have ok : grpX (if g + 1 = y.m then 641 else 414) (decide (g + 1 = y.m)) = true := by
    by_cases h0 : g + 1 = y.m
    · simp only [h0, ite_true, decide_true]; exact ok.2
    · simp only [h0, ite_false, decide_false]; exact ok.1
  refine PSt.toX (vc := []) (L := sumL) (W := fun _ ↦ False) hlift hpl hr hg hS (by simp) ok ?_ (by decide) (fun q hq h0 ↦ absurd h0 ((show ∀ q ∈ pg.lim, ¬ 0 < q.1 by decide) q hq)) fun s1 d1 r1 _ hi1 t1 ↦ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · rw [ev_not, eval_ult (show (Sym.reg .rdi).eval env = _ from hdi) (show (Sym.reg .r8).eval env = _ from G.r8) (by omega) (by omega), decide_eq_true hw]; decide
    · rw [ev_not, eval_ult lc (show (Sym.reg .rsi).eval env = _ from hsi) (by omega) (by omega), decide_eq_true hc]; decide
    · rw [ev_not, eval_ult lc (show (Sym.reg .r11).eval env = _ from h11) (by omega) (by omega), decide_eq_true hc]; decide
    · rw [cz]
      by_cases h0 : g + 1 = y.m
      · simp [h0]
      · simp [h0, show y.m ≠ g + 1 from fun h ↦ h0 h.symm]
  have wf1 := hr.wf hg (A.kept.trans d1.kept)
  have g1 : ∀ {r}, r ∉ [Reg64.rax, .rdi, .r9, .r10] → s1.data.regs.get64 r = st.data.regs.get64 r := fun hr ↦ d1.regs _ hr
  have x1 : ∀ a : BitVec 64, a ^^^ 0#64 = a := fun a ↦ BitVec.xor_zero
  have l0 : ∀ {i : Nat} {v : Nat → BitVec 64} {l : Nat}, elOf fs i = liftF v l → limbN (elOf fs) (3 * i) = v l := fun {i v l} h ↦ nm_limb (c := 0) h (by decide)
  refine cont s1 ⟨(G.D.trans d1 (W'' := fun _ ↦ False) fun _ h ↦ h.elim id id).mono (fun r hr ↦ ?_) (fun q hq ↦ ⟨q, hq, Nat.le_refl _, Nat.le_refl _⟩) fun _ h ↦ h, hi1, ?_, ?_, ?_, (g1 (by simp)).trans G.r8, fun hi ↦ ?_⟩
  · exact (List.mem_append.1 hr).elim id fun h ↦ mem_ch (by decide) h
  · refine .of_tab hr wf1 hl.1 (fun e he ↦ t1 e (List.mem_append_left _ (List.mem_append_left _ he))) fun l hl c' hc' h ↦ ?_
    rw [den_addT, dP l hl c' hc' h, accU, coef_xor, half_xor]
    refine congrArg _ (den_mix (w := y.fa (2 + 2 * g)) (v := y.ka (y.col g)) hc' ?_ ?_ h)
    · exact (x1 _).trans (nm_limb (e0 l hl) hc')
    · rw [hcd]; exact (x1 _).trans (l0 (e2 l hl))
  · refine .of_tab hr wf1 hl.2.1 (fun e he ↦ t1 e (List.mem_append_left _ (List.mem_append_right _ he))) fun l hl c' hc' h ↦ ?_
    rw [den_addT, dR l hl c' hc' h, accU, coef_xor, half_xor]
    refine congrArg _ (den_mix (w := y.fb (2 + 2 * g)) (v := y.kb (y.col g)) hc' ?_ ?_ h)
    · exact (x1 _).trans (nm_limb (e1 l hl) hc')
    · rw [hcd]; exact (x1 _).trans (l0 (e3 l hl))
  · refine .of_tab hr wf1 hl.2.2 (fun e he ↦ t1 e (List.mem_append_right _ he)) fun l hl c' hc' h ↦ ?_
    rw [den_addT, dS l hl c' hc' h, accU, coef_xor, half_xor]
    refine congrArg _ (den_mix (w := fun l ↦ (y.fa (2 + 2 * g) l).add (y.fb (2 + 2 * g) l)) (v := fun l ↦ y.ka (y.col g) l ^^^ y.kb (y.col g) l) hc' ?_ ?_ h)
    · rw [limb_add]
      exact congrArg₂ _ (nm_limb (e0 l hl) hc') ((x1 _).trans (nm_limb (e1 l hl) hc'))
    · rw [hcd]; exact congrArg₂ _ (l0 (e2 l hl)) ((x1 _).trans (l0 (e3 l hl)))
  · have h0 : g + 1 ≠ y.m := fun h ↦ by rw [ite_eq_left h] at hi; cases hi
    exact ⟨by omega, (g1 (by simp)).trans hcx, (g1 (by simp)).trans hdx, (r1 (.rdi, .bin .add .W64 (.lit 2) (.reg .rdi)) (by simp)).trans ((ev_add (ev_lit 2) (show (Sym.reg .rdi).eval env = _ from hdi)).trans (congrArg (BitVec.ofNat 64) (by omega))),
      (r1 (.r10, incG) (by simp)).trans e10, (r1 (.r9, .bin .add .W64 (.lit 384) (.reg .r9)) (by simp)).trans ((ev_add (ev_lit 384) (show (Sym.reg .r9).eval env = _ from h9)).trans (congrArg (BitVec.ofNat 64) (by omega))),
      (g1 (by simp)).trans hsi, (g1 (by simp)).trans h11⟩

/-- **All groups.** -/
theorem grp_loopX (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed Closure6Closure0Closure1.code k) {y : Bk} {s0 : MachineState} (A0 : AtX x k 363 s0) (M : BkMem x y s0.data.dmem)
    (hR : ∀ a, x.R a → s0.data.dmem.get? a = x.m0.dmem.get? a) (h12 : reg s0.data .r12 = off y.hi 544) (h13 : reg s0.data .r13 = off y.lo 544) (hbx : reg s0.data .rbx = y.kL) (h15 : reg s0.data .r15 = y.kH)
    {R : MachineState → Prop} (cont : ∀ st', GmSt x k y s0 641 y.m st' → Eventually tr R st') : ∀ (q g : Nat) (st : MachineState), g + q = y.m → GmSt x k y s0 (if g = y.m then 641 else 414) g st → Eventually tr R st := by
  intro q
  induction q with
  | zero =>
    intro g st hq G
    obtain rfl : g = y.m := by omega
    rw [ite_eq_left rfl] at G
    exact cont st G
  | succ q ih =>
    intro g st hq G
    rw [ite_eq_right (by omega)] at G
    exact grp_stepX hlift hpl A0 M hR h12 h13 hbx h15 G fun s1 G1 ↦ ih (g + 1) s1 (by omega) G1

/-! ## The tail -/

omit [Host] in
theorem name_tab {f : Loc → BitVec 64} {b : Nat → BitVec 64} {D : Nat → List Term} (hD : ∀ n, den b (D n) = b n) {xs tab tab' : Tab} (ht : nameT D xs tab = some tab') (h : ∀ e ∈ tab, f e.1 = den b e.2) :
    ∀ e ∈ tab', f e.1 = den b e.2 := by
  unfold nameT at ht
  split at ht
  · rename_i hx
    cases ht
    intro e he
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 he
    split
    · rename_i l hl
      have h1 := List.all_eq_true.mp hx _ (mem_lookup hl)
      split at h1
      · rename_i l' hl'
        rw [h _ (mem_lookup hl'), ProverX64V3Clmul.KeccakGkr.RowsSums.eq_of_addT (of_decide_eq_true h1), ProverX64V3Clmul.KeccakGkr.RowsSums.den_expandT hD]
      · cases h1
    · exact h q hq
  · cases ht

omit [Host] in
theorem same_tab {f : Loc → BitVec 64} {b : Nat → BitVec 64} {tab tab' : Tab} (ht : sameT tab tab' = true) (h : ∀ e ∈ tab, f e.1 = den b e.2) : ∀ e ∈ tab', f e.1 = den b e.2 := fun e he ↦ by
  have h1 := List.all_eq_true.mp ht e he
  split at h1
  · rename_i l hl
    rw [h _ (mem_lookup hl)]
    exact ProverX64V3Clmul.KeccakGkr.RowsSums.eq_of_addT (of_decide_eq_true h1)
  · cases h1

omit [Host] in
theorem cst14 {d : MachineData} [Kraken.Labels] {p : Ph} {bs : List (BitVec 64 × Nat)} {env : Env} (h : ∀ q ∈ kT14, p.at bs d q.1 = q.2.eval env) (hi : Hi d allMm) : Cst vT14 d := by
  intro q hq j hj
  simp only [vT14, List.mem_singleton] at hq
  subst hq
  by_cases h4 : j < 4
  · exact h (.vr .mm14 j, .lit (tab4.getD j 0)) (List.mem_map.2 ⟨j, List.mem_range.2 h4, rfl⟩)
  · rw [hi .mm14 (by simp [allMm]) j (by omega) hj]
    have : tab4.getD j 0 = 0 := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by show 4 ≤ j; omega)]; rfl
    rw [this]
    rfl

omit [Host] in
private theorem tailXD_ok {f0 g0 : Nat → F192} {uP uR uS : Nat → F192Unreduced} {fs : List (Nat → F192)}
    (h0 : fs.getD 0 (fun _ ↦ ⟨0, 0, 0⟩) = f0) (h1 : fs.getD 1 (fun _ ↦ ⟨0, 0, 0⟩) = g0) (h2 : fs.getD 2 (fun _ ↦ ⟨0, 0, 0⟩) = fun l ↦ wE false (uP l)) (h3 : fs.getD 3 (fun _ ↦ ⟨0, 0, 0⟩) = fun l ↦ wE true (uP l))
    (h4 : fs.getD 4 (fun _ ↦ ⟨0, 0, 0⟩) = fun l ↦ wE false (uR l)) (h5 : fs.getD 5 (fun _ ↦ ⟨0, 0, 0⟩) = fun l ↦ wE true (uR l)) (h6 : fs.getD 6 (fun _ ↦ ⟨0, 0, 0⟩) = fun l ↦ wE false (uS l))
    (h7 : fs.getD 7 (fun _ ↦ ⟨0, 0, 0⟩) = fun l ↦ wE true (uS l)) (h9 : fs.getD 9 (fun _ ↦ ⟨0, 0, 0⟩) = fun l ↦ (f0 l).add (uP l).reduce) (h10 : fs.getD 10 (fun _ ↦ ⟨0, 0, 0⟩) = fun l ↦ (g0 l).add (uR l).reduce)
    (h11 : fs.getD 11 (fun _ ↦ ⟨0, 0, 0⟩) = fun l ↦ (uS l).reduce) (i : Nat) : den (limbN (elOf fs)) (tailXD i) = limbN (elOf fs) i := by
  have hl : i / 3 % 8 < 8 := by omega
  have hc : i % 3 < 3 := by omega
  have pl : ∀ q l c, (prodN q l c true).all (fun t ↦ t.1 = 0) = true := fun _ _ _ ↦ rfl
  have at' : ∀ a, i / 24 = a → ∀ f, fs.getD a (fun _ ↦ ⟨0, 0, 0⟩) = f → limbN (elOf fs) i = limb (f (i / 3 % 8)) (i % 3) := fun a ha f hf ↦ by
    unfold limbN
    rw [show i / 3 = 8 * a + i / 3 % 8 by omega, elOf_at _ _ hl, hf, show (8 * a + i / 3 % 8) % 8 = i / 3 % 8 by omega]
  have e0 := elOf_at fs 0 hl
  rw [Nat.mul_zero, Nat.zero_add] at e0
  have e1 : elOf fs (8 + i / 3 % 8) = _ := elOf_at fs 1 hl
  unfold tailXD
  simp only
  split
  · rename_i h
    rw [at' 9 h _ h9, den_append, den_redW (pl _ _ _), den_nm _ _ hc, den_prodN (a := 2) h2 h3 hl hc, den_prodN (a := 2) h2 h3 hl hc, ← limb_reduce _ hc, limb_add, e0, h0]
  · split
    · rename_i h
      rw [at' 10 h _ h10, den_append, den_redW (pl _ _ _), den_nm _ _ hc, den_prodN (a := 4) h4 h5 hl hc, den_prodN (a := 4) h4 h5 hl hc, ← limb_reduce _ hc, limb_add, e1, h1]
    · split
      · rename_i h
        rw [at' 11 h _ h11, den_redW (pl _ _ _), den_prodN (a := 6) h6 h7 hl hc, den_prodN (a := 6) h6 h7 hl hc, ← limb_reduce _ hc]
      · exact den_nmT _ i

/-- **The block's tail**: the two first sums, reduced, with the constant columns added, and the third one, reduced, are multiplied by `eqr`'s elements into the worker's accumulators. -/
theorem tail_stepX (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed Closure6Closure0Closure1.code k) (A : AtX x k 649 st) (tb : TblAt tblX x) (hR : ∀ a, x.R a → st.data.dmem.get? a = x.m0.dmem.get? a)
    {lo hi sl eqP : BitVec 64} {r : Nat} (oL : WObj x lo 192) (oH : WObj x hi 192) (oS : WObj x sl 1184) (oE : Obj x (off eqP (192 * r)) 192) (aL : lo.toNat % 32 = 0) (aH : hi.toNat % 32 = 0) (aS : sl.toNat % 32 = 0)
    (ap : Apart lo 192 hi 192) (as1 : Apart lo 192 sl 1184) (as2 : Apart hi 192 sl 1184) (hdi : reg st.data .rdi = BitVec.ofNat 64 (8 * r)) (f960 : FV x st.data 960 lo) (f752 : FV x st.data 752 hi) (f40 : FV x st.data 40 sl)
    (f720 : FV x st.data 720 eqP) {f0 g0 fq : Nat → F192} (v0 : VecW st.data.dmem lo f0) (w0 : VecW st.data.dmem hi g0) (hq : ∀ i < 24, WAt x.m0.dmem (off eqP (192 * r)) (8 * i) (limb (fq (i / 3)) (i % 3)))
    {uP uR uS a1 a2 a3 : Nat → F192Unreduced} (sP : SumF x st.data locP uP) (sR : SumF x st.data locR uR) (sS : SumF x st.data locS uS) (c1 : ProdW st.data.dmem (off sl 32) a1) (c2 : ProdW st.data.dmem (off sl 416) a2)
    (c3 : ProdW st.data.dmem (off sl 800) a3) (hv : Hi st.data vS) {R : MachineState → Prop}
    (cont : ∀ st', Did x (Host.addrOf (k + 1234)) [.rax, .rcx, .rdx, .rsi] msgL (InRange (off sl 32) 1152) st st' → ProdW st'.data.dmem (off sl 32) (fun l ↦ (a1 l).xor (mulUnreduced ((f0 l).add (uP l).reduce) (fq l))) →
      ProdW st'.data.dmem (off sl 416) (fun l ↦ (a2 l).xor (mulUnreduced ((g0 l).add (uR l).reduce) (fq l))) → ProdW st'.data.dmem (off sl 800) (fun l ↦ (a3 l).xor (mulUnreduced (uS l).reduce (fq l))) → Eventually tr R st') : Eventually tr R st := by
  have hg := A.good
  have hf := A.fsz
  let bs : List (BitVec 64 × Nat) := fr x [((Kraken.label! tblX).toBitVec, 32), (lo, 192), (hi, 192), (sl, 1184), (off eqP (192 * r), 192)]
  have hr : ∀ regs al L, Rgs x (pt regs al L) bs := fun regs al L ↦ by
    have hro : (pt regs al L).ro = [1, 5] := rfl
    refine rgs_ap (F := 1912) A.fsz (by rw [hro]; decide) (fun r a n hb ↦ ?_) fun r a n r' a' n' hb hb' hne h h' ↦ ?_
    · have hi : r < 5 := (List.getElem?_eq_some_iff.1 hb).1
      rw [hro]
      interval_cases r <;> cases hb
      exacts [⟨fun _ ↦ tb.obj, fun h ↦ absurd (by decide) h⟩, ⟨fun h ↦ absurd h (by decide), fun _ ↦ oL⟩, ⟨fun h ↦ absurd h (by decide), fun _ ↦ oH⟩, ⟨fun h ↦ absurd h (by decide), fun _ ↦ oS⟩, ⟨fun _ ↦ oE, fun h ↦ absurd (by decide) h⟩]
    · have h5 : ∀ r < 5, r + 1 ∉ [1, 5] → r = 1 ∨ r = 2 ∨ r = 3 := by decide
      rw [hro] at h h'
      rcases h5 r (List.getElem?_eq_some_iff.1 hb).1 h with rfl | rfl | rfl <;> rcases h5 r' (List.getElem?_eq_some_iff.1 hb').1 h' with rfl | rfl | rfl <;>
        first | exact absurd rfl hne | (cases hb; cases hb'; first | assumption | exact apart_symm (by assumption))
  let fs : List (Nat → F192) := [f0, g0, fun l ↦ wE false (uP l), fun l ↦ wE true (uP l), fun l ↦ wE false (uR l), fun l ↦ wE true (uR l), fun l ↦ wE false (uS l), fun l ↦ wE true (uS l), fq,
    fun l ↦ (f0 l).add (uP l).reduce, fun l ↦ (g0 l).add (uR l).reduce, fun l ↦ (uS l).reduce, fun l ↦ wE false (a1 l), fun l ↦ wE true (a1 l), fun l ↦ wE false (a2 l), fun l ↦ wE true (a2 l), fun l ↦ wE false (a3 l), fun l ↦ wE true (a3 l)]
  have e0 : ∀ l < 8, elOf fs l = f0 l := fun l hl ↦ by have := elOf_at fs 0 hl; rwa [Nat.mul_zero, Nat.zero_add] at this
  have e1 : ∀ l < 8, elOf fs (8 + l) = g0 l := fun l hl ↦ elOf_at fs 1 hl
  have e8 : ∀ l < 8, elOf fs (64 + l) = fq l := fun l hl ↦ elOf_at fs 8 hl
  have e9 : ∀ l < 8, elOf fs (72 + l) = (f0 l).add (uP l).reduce := fun l hl ↦ elOf_at fs 9 hl
  have e10 : ∀ l < 8, elOf fs (80 + l) = (g0 l).add (uR l).reduce := fun l hl ↦ elOf_at fs 10 hl
  have e11 : ∀ l < 8, elOf fs (88 + l) = (uS l).reduce := fun l hl ↦ elOf_at fs 11 hl
  have dP : ∀ l < 8, ∀ c < 3, ∀ h, den (limbN (elOf fs)) (prodN 16 l c h) = half h (coef (uP l) c) := fun l hl c hc h ↦ den_prodN (a := 2) rfl rfl hl hc h
  have dR : ∀ l < 8, ∀ c < 3, ∀ h, den (limbN (elOf fs)) (prodN 32 l c h) = half h (coef (uR l) c) := fun l hl c hc h ↦ den_prodN (a := 4) rfl rfl hl hc h
  have dS : ∀ l < 8, ∀ c < 3, ∀ h, den (limbN (elOf fs)) (prodN 48 l c h) = half h (coef (uS l) c) := fun l hl c hc h ↦ den_prodN (a := 6) rfl rfl hl hc h
  have d1 : ∀ l < 8, ∀ c < 3, ∀ h, den (limbN (elOf fs)) (prodN 96 l c h) = half h (coef (a1 l) c) := fun l hl c hc h ↦ den_prodN (a := 12) rfl rfl hl hc h
  have d2 : ∀ l < 8, ∀ c < 3, ∀ h, den (limbN (elOf fs)) (prodN 112 l c h) = half h (coef (a2 l) c) := fun l hl c hc h ↦ den_prodN (a := 14) rfl rfl hl hc h
  have d3 : ∀ l < 8, ∀ c < 3, ∀ h, den (limbN (elOf fs)) (prodN 128 l c h) = half h (coef (a3 l) c) := fun l hl c hc h ↦ den_prodN (a := 16) rfl rfl hl hc h
  have hD := tailXD_ok (fs := fs) (f0 := f0) (g0 := g0) (uP := uP) (uR := uR) (uS := uS) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hl := locX_ok
  rw [← hf] at hl
  have o0 : ∀ a : BitVec 64, off a 0 = a := fun a ↦ BitVec.add_zero a
  have oW : ∀ a, InRange (off sl 32) 1152 a → x.O a := fun a ha ↦ obj_in (oS.part (by decide) (by decide)) ha
  have hLm : ∀ q ∈ msgL, q.2 ≤ x.fsz + 8 := by rw [hf]; decide
  have n32 := ProverX64V3Clmul.KeccakGkr.StepSums.toNat_off oS.1 (i := 32) (by decide)
  have i32 : InRange (off sl 32) 1152 = fun q ↦ sl.toNat + 32 ≤ q.toNat ∧ q.toNat < sl.toNat + 1184 := by
    funext q
    rw [Sym.inRange_iff (oS.part (o := 32) (m := 1152) (by decide) (by decide)).1, n32]
  have hW : ∀ regs al L, ∀ q ∈ (pt regs al L).lim, 0 < q.1 → ∀ a n, bs[q.1]? = some (a, n) → ∀ u, a.toNat + q.2.1 ≤ u.toNat → u.toNat < a.toNat + q.2.2 → InRange (off sl 32) 1152 u := fun regs al L q hq h0 a n hb u h1 h2 ↦ by
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨z, -, rfl⟩ := List.mem_map.1 hq
      exact absurd h0 (Nat.lt_irrefl _)
    · obtain rfl := List.mem_singleton.1 hq
      cases hb
      rw [i32]
      exact ⟨h1, h2⟩
  have hL : ∀ regs al L, ∀ q ∈ (pt regs al L).lim, q.1 = 0 → q.2 ∈ L := fun regs al L q hq h0 ↦ by
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hq
      exact hz
    · obtain rfl := List.mem_singleton.1 hq
      cases h0
  -- every stretch's start
  have mk : ∀ {i : Nat} {s : MachineState} {vl : List RegMm} {tab : Tab} (regs : List (Reg64 × Sym)) (al : List (Sym × Nat × Int)) (L : List (Nat × Nat)), AtX x k i s → (∀ a, x.R a → s.data.dmem.get? a = x.m0.dmem.get? a) → Hi s.data vl →
      (∀ q ∈ regs, s.data.regs.get64 q.1 = q.2.eval ((pt regs al L).env bs s.data)) → (∀ q ∈ al, q.1.eval ((pt regs al L).env bs s.data) = ((pt regs al L).env bs s.data).base q.2.1 + BitVec.ofInt 64 q.2.2) →
      (∀ e ∈ tab, (pt regs al L).at bs s.data e.1 = den (limbN (elOf fs)) e.2) → PSt (pt regs al L) bs k i s.data vl (limbN (elOf fs)) tab s := fun {i s vl tab} regs al L A' hR' hv' h1 h2 h3 ↦ by
    refine (hr regs al L).start hg A'.kept A'.pc ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_ ?_ ?_ h2 (tb.words rfl hR') hv' h3
    · intro q hq
      obtain rfl := List.mem_singleton.1 hq
      rfl
    · intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact A'.rsp.trans (rsp_x x)
      · exact h1 q hq
    · intro q hq
      simp only [pt, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [A'.al0, align32 rfl tb.al, align32 rfl aL, align32 rfl aH, align32 rfl aS]
  have ld : ∀ {i : Nat} {s : MachineState} {o : Nat} {v : BitVec 64} (regs : List (Reg64 × Sym)) (al : List (Sym × Nat × Int)) (L : List (Nat × Nat)), AtX x k i s → FV x s.data o v → o ≤ 1880 →
      (Sym.load 0 (32 + o) 8).eval ((pt regs al L).env bs s.data) = v := fun regs al L A' h1 h2 ↦ fv_eval A' (hr regs al L) h1 h2
  have mn : ∀ {s s' : MachineState} {pc : Int64} {ch : List Reg64} {L : List (Nat × Nat)}, Did x pc ch L (InRange (off sl 32) 1152) s s' → (ch.all fun r ↦ [Reg64.rax, .rcx, .rdx, .rsi].any (· == r)) = true →
      (∀ q ∈ L, ∃ q' ∈ msgL, q'.1 ≤ q.1 ∧ q.2 ≤ q'.2) → Did x pc [.rax, .rcx, .rdx, .rsi] msgL (InRange (off sl 32) 1152) s s' := fun d h h' ↦ d.mono (fun _ hr ↦ mem_ch h hr) h' fun _ h ↦ h
  have tr2 : ∀ {s s' s'' : MachineState} {pc pc' : Int64}, Did x pc [.rax, .rcx, .rdx, .rsi] msgL (InRange (off sl 32) 1152) s s' → Did x pc' [.rax, .rcx, .rdx, .rsi] msgL (InRange (off sl 32) 1152) s' s'' →
      Did x pc' [.rax, .rcx, .rdx, .rsi] msgL (InRange (off sl 32) 1152) s s'' := fun h1 h2 ↦
    (h1.trans h2 (W'' := InRange (off sl 32) 1152) fun _ h ↦ h.elim id id).mono (fun r hr ↦ by simpa only [List.mem_append, or_self] using hr) (fun q hq ↦ ⟨q, hq, Nat.le_refl _, Nat.le_refl _⟩) fun _ h ↦ h
  have sR' : ∀ {s : MachineState} {pc : Int64}, Did x pc [.rax, .rcx, .rdx, .rsi] msgL (InRange (off sl 32) 1152) st s → ∀ a, x.R a → s.data.dmem.get? a = x.m0.dmem.get? a := fun d a ha ↦ (d.read hg hLm oW ha).trans (hR a ha)
  have full : ∀ q ∈ msgL, ∃ q' ∈ msgL, q'.1 ≤ q.1 ∧ q.2 ≤ q'.2 := fun q hq ↦ ⟨q, hq, Nat.le_refl _, Nat.le_refl _⟩
  -- `eqr`'s address
  have e24 : ∀ (env : Env) (a b : Sym), a.eval env = eqP → b.eval env = BitVec.ofNat 64 (8 * r * 3) → (Sym.bin .add .W64 a (.bin .mul .W64 b (.lit 8))).eval env = off eqP (192 * r) + BitVec.ofInt 64 0 := fun env a b h1 h2 ↦ by
    refine (congrArg₂ (BinOp.apply .add .W64) h1 (ev_mul h2 (ev_lit 8))).trans ?_
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show 8 * r * 3 * 8 = 192 * r by omega]
    exact (BitVec.add_zero _).symm
  have trip : ∀ env : Env, env.regs .rdi = BitVec.ofNat 64 (8 * r) → tripS.eval env = BitVec.ofNat 64 (8 * r * 3) := fun env h ↦
    (ev_add (show (Sym.reg .rdi).eval env = _ from h) (ev_mul (show (Sym.reg .rdi).eval env = _ from h) (ev_lit 2))).trans (congrArg (BitVec.ofNat 64) (by omega))
  obtain ⟨t6, h1, hs⟩ := any_some tailX_ok
  obtain ⟨t5, h1, h6⟩ := Option.bind_eq_some_iff.1 h1
  obtain ⟨t4, h1, h5⟩ := Option.bind_eq_some_iff.1 h1
  obtain ⟨t3, h1, h4⟩ := Option.bind_eq_some_iff.1 h1
  obtain ⟨t2, h1, h3⟩ := Option.bind_eq_some_iff.1 h1
  obtain ⟨t1, h0, h2⟩ := Option.bind_eq_some_iff.1 h1
  obtain ⟨t0, h0, h1⟩ := Option.bind_eq_some_iff.1 h0
  obtain ⟨r0, h0, n0⟩ := Option.bind_eq_some_iff.1 h0
  obtain ⟨r1, h1, n1⟩ := Option.bind_eq_some_iff.1 h1
  obtain ⟨r2, h2, n2⟩ := Option.bind_eq_some_iff.1 h2
  obtain ⟨r3, h3, n3⟩ := Option.bind_eq_some_iff.1 h3
  obtain ⟨r4, h4, n4⟩ := Option.bind_eq_some_iff.1 h4
  obtain ⟨r5, h5, n5⟩ := Option.bind_eq_some_iff.1 h5
  have wf0 := (hr [] pt0.aliases sumL).wf hg A.kept
  have S0 : PSt pt0 bs k 649 st.data vS (limbN (elOf fs)) tailX0 st := by
    refine mk [] pt0.aliases sumL A hR hv (fun _ hm ↦ by cases hm) ?_ ?_
    · simp only [pt0, pt, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨(ld [] pt0.aliases sumL A (o := 960) f960 (by decide)).trans (BitVec.add_zero _).symm, e24 _ _ _ (ld [] pt0.aliases sumL A (o := 720) f720 (by decide)) (trip _ hdi)⟩
    · intro e he
      simp only [tailX0, List.mem_append] at he
      rcases he with (((((((he | he) | he) | he) | he) | he) | he) | he) | he
      · exact vec_tab wf0 (r := 2) (n := 192) rfl (by decide) ((o0 lo).symm ▸ v0) e0 e he
      · exact vec_tab wf0 (r := 3) (n := 192) rfl (by decide) ((o0 hi).symm ▸ w0) e1 e he
      · exact sP.tab (hr _ _ _) wf0 hl.1 dP e he
      · exact sR.tab (hr _ _ _) wf0 hl.2.1 dR e he
      · exact sS.tab (hr _ _ _) wf0 hl.2.2 dS e he
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
        have hi := List.mem_range.1 hi
        rw [den_nmT]
        have h1 : WAt st.data.dmem (off (off eqP (192 * r)) 0) (8 * i) (limb (fq (i / 3)) (i % 3)) := by
          rw [o0]
          exact (hq i hi).of_agree fun t ht ↦ hR _ (oE.2.2 _ (by omega))
        have h2 := at_of_wAt wf0 (r := 5) (o := 0) (n := 192) rfl h1 (by omega)
        rw [Nat.zero_add] at h2
        refine h2.trans ?_
        unfold limbN
        rw [show (3 * 64 + i) / 3 = 64 + i / 3 by omega, show (3 * 64 + i) % 3 = i % 3 by omega, e8 _ (by omega)]
      · exact prod_tab wf0 (r := 4) (n := 1184) rfl (by decide) c1 (fun l hl c hc h ↦ (d1 l hl c hc h).symm) e he
      · exact prod_tab wf0 (r := 4) (n := 1184) rfl (by decide) c2 (fun l hl c hc h ↦ (d2 l hl c hc h).symm) e he
      · exact prod_tab wf0 (r := 4) (n := 1184) rfl (by decide) c3 (fun l hl c hc h ↦ (d3 l hl c hc h).symm) e he
  refine PSt.toA hlift hpl (hr _ _ _) hg S0 (vc := []) (by simp) h0 (hL _ _ _) (hW _ _ _) fun s1 D1 x1 _ v1 T1 ↦ ?_
  have X1 := mn D1 (by decide) (by decide)
  have A1 := A.next D1 (by simp)
  have z0 : ∀ a : BitVec 64, a = a + BitVec.ofInt 64 0 := fun a ↦ (BitVec.add_zero _).symm
  have fk : ∀ {s : MachineState} {pc : Int64} {o : Nat} {v : BitVec 64}, FV x st.data o v → Did x pc [.rax, .rcx, .rdx, .rsi] msgL (InRange (off sl 32) 1152) st s → (offL msgL (32 + o) && decide (o ≤ 1880)) = true → FV x s.data o v :=
    fun h d h' ↦ h.did d hg hf oW h'
  have S1 : PSt pt1 bs k 715 s1.data allMm (limbN (elOf fs)) t0 s1 := by
    refine mk _ _ _ A1 (sR' X1) v1 ?_ ?_ (name_tab hD n0 T1)
    · simp only [List.mem_singleton, forall_eq]
      exact ((x1 (.rsi, .load 0 992 8) (by simp)).trans (ld [] pt0.aliases sumL A (o := 960) f960 (by decide))).trans (z0 _)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨(ld _ _ _ A1 (o := 40) (fk f40 X1 (by decide)) (by decide)).trans (z0 _), e24 _ _ _ ((x1 (.rdx, .load 0 752 8) (by simp)).trans (ld [] pt0.aliases sumL A (o := 720) f720 (by decide))) ((x1 (.rax, tripS) (by simp)).trans (trip _ hdi))⟩
  refine PSt.toA hlift hpl (hr _ _ _) hg S1 (vc := []) (by simp) h1 (hL _ _ _) (hW _ _ _) fun s2 D2 x2 _ v2 T2 ↦ ?_
  have X2 := tr2 X1 (mn D2 (by decide) full)
  have A2 := A1.next D2 (by simp)
  have rc2 : reg s2.data .rcx = sl + BitVec.ofInt 64 0 := ((x2 (.rcx, .load 0 72 8) (by simp)).trans (ld _ _ _ A1 (o := 40) (fk f40 X1 (by decide)) (by decide))).trans (z0 _)
  have S2 : PSt pt2 bs k 856 s2.data allMm (limbN (elOf fs)) t1 s2 := by
    refine mk _ _ _ A2 (sR' X2) v2 ?_ ?_ (name_tab hD n1 T2)
    · simp only [List.mem_singleton, forall_eq]
      exact rc2
    · simp only [List.mem_singleton, forall_eq]
      exact (ld _ _ _ A2 (o := 752) (fk f752 X2 (by decide)) (by decide)).trans (z0 _)
  refine PSt.toA hlift hpl (hr _ _ _) hg S2 (vc := []) (by simp) h2 (hL _ _ _) (hW _ _ _) fun s3 D3 x3 _ v3 T3 ↦ ?_
  have X3 := tr2 X2 (mn D3 (by decide) full)
  have A3 := A2.next D3 (by simp)
  have rc3 : reg s3.data .rcx = sl + BitVec.ofInt 64 0 := (D3.regs _ (by simp)).trans rc2
  have ra3 : reg s3.data .rax = hi + BitVec.ofInt 64 0 := ((x3 (.rax, .load 0 784 8) (by simp)).trans (ld _ _ _ A2 (o := 752) (fk f752 X2 (by decide)) (by decide))).trans (z0 _)
  have sg : ∀ {i : Nat} {s : MachineState} {vl : List RegMm} {tab : Tab}, AtX x k i s → (∀ a, x.R a → s.data.dmem.get? a = x.m0.dmem.get? a) → Hi s.data vl → reg s.data .rcx = sl + BitVec.ofInt 64 0 → reg s.data .rax = hi + BitVec.ofInt 64 0 →
      (∀ e ∈ tab, pt3.at bs s.data e.1 = den (limbN (elOf fs)) e.2) → PSt pt3 bs k i s.data vl (limbN (elOf fs)) tab s := fun A' hR' hv' h1 h2 h3 ↦ by
    refine mk _ _ _ A' hR' hv' ?_ (fun _ hm ↦ by cases hm) h3
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨h1, h2⟩
  refine PSt.toA hlift hpl (hr _ _ _) hg (sg A3 (sR' X3) v3 rc3 ra3 (name_tab hD n2 T3)) (vc := []) (by simp) h3 (hL _ _ _) (hW _ _ _) fun s4 D4 _ m4 v4 T4 ↦ ?_
  have X4 := tr2 X3 (mn D4 (by decide) full)
  have A4 := A3.next D4 (by simp)
  have rc4 := (D4.regs .rcx (by simp)).trans rc3
  have ra4 := (D4.regs .rax (by simp)).trans ra3
  refine PSt.toA hlift hpl (hr _ _ _) hg (sg A4 (sR' X4) v4 rc4 ra4 (name_tab hD n3 T4)) (vc := vT14) (cst14 (env := pt3.env bs s3.data) (p := pt3) (bs := bs) m4 v4) h4 (hL _ _ _) (hW _ _ _) fun s5 D5 _ m5 v5 T5 ↦ ?_
  have X5 := tr2 X4 (mn D5 (by decide) full)
  have A5 := A4.next D5 (by simp)
  have rc5 := (D5.regs .rcx (by simp)).trans rc4
  have ra5 := (D5.regs .rax (by simp)).trans ra4
  refine PSt.toA hlift hpl (hr _ _ _) hg (sg A5 (sR' X5) v5 rc5 ra5 (name_tab hD n4 T5)) (vc := vT14) (cst14 (env := pt3.env bs s4.data) (p := pt3) (bs := bs) m5 v5) h5 (hL _ _ _) (hW _ _ _) fun s6 D6 _ _ v6 T6 ↦ ?_
  have X6 := tr2 X5 (mn D6 (by decide) full)
  have A6 := A5.next D6 (by simp)
  have rc6 := (D6.regs .rcx (by simp)).trans rc5
  have ra6 := (D6.regs .rax (by simp)).trans ra5
  refine PSt.toA hlift hpl (hr _ _ _) hg (sg A6 (sR' X6) v6 rc6 ra6 (name_tab hD n5 T6)) (vc := []) (by simp) h6 (hL _ _ _) (hW _ _ _) fun s7 D7 _ _ _ T7 ↦ ?_
  have X7 := tr2 X6 (mn D7 (by decide) full)
  have wf7 := (hr pt3.regs [] msgL).wf hg (A6.kept.trans D7.kept)
  have hT := same_tab hs T7
  have z : ∀ a : F192, a.add ⟨0, 0, 0⟩ = a := fun a ↦ by simp [F192.add]
  refine cont s7 X7 ?_ ?_ ?_
  · refine prodW_of_tab wf7 (r := 4) (n := 1184) rfl (by decide) (fun e he ↦ hT e (List.mem_append_left _ (List.mem_append_left _ he))) fun l hl c hc h ↦ ?_
    rw [accT, den_addT, d1 l hl c hc h, den_coefT h _ _ hc, coef_xor, half_xor]
    simp only [sumE, List.foldr, z, e8 l hl, e9 l hl]
  · refine prodW_of_tab wf7 (r := 4) (n := 1184) rfl (by decide) (fun e he ↦ hT e (List.mem_append_left _ (List.mem_append_right _ he))) fun l hl c hc h ↦ ?_
    rw [accT, den_addT, d2 l hl c hc h, den_coefT h _ _ hc, coef_xor, half_xor]
    simp only [sumE, List.foldr, z, e8 l hl, e10 l hl]
  · refine prodW_of_tab wf7 (r := 4) (n := 1184) rfl (by decide) (fun e he ↦ hT e (List.mem_append_right _ he)) fun l hl c hc h ↦ ?_
    rw [accT, den_addT, d3 l hl c hc h, den_coefT h _ _ hc, coef_xor, half_xor]
    simp only [sumE, List.foldr, z, e8 l hl, e11 l hl]

end

end ProverAsm.Bus.X64.Table.Exp
