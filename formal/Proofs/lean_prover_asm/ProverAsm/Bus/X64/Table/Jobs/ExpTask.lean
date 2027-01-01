module

public import ProverAsm.Bus.X64.Table.Jobs.ExpLoop
import ProverAsm.Heavy

/-!
# The job of `table_sumcheck::expand`: one task

`task_turn` is a task from the claim's loop's head to its next turn: the head, the used columns' rows, the width, the blocks, and the step to the next task.
-/

namespace ProverAsm.Bus.X64.Table.Exp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.FieldE ProverAsm.Runtime
open ProverAsm.Statement.Commit (off)
open ProverX64V3Clmul.Whir.Slots
open ProverAsm.Bus.X64.Table.Fold
open ProverAsm.Bus.X64.Table.Ent (EntG offs)
open ProverX64V3Clmul.Bus

@[expose] public section

def xn : Ph := { cx with lim := [(0, 176, 184)] }
def incT : Sym := .bin .add .W64 (.load 0 168 8) (.lit 1)
def nxtOk (j : Nat) (b : Bool) : Bool := goesX Closure6Closure0Closure1.code xn [] [] [] [49, 1357] 1241 j [.rdi, .r13, .r15] [(.rdi, .load 0 184 8), (.r13, .load 0 712 8), (.r15, incT)]
  [(.mem 0 176, .bin .sub .W64 (.load 0 176 8) (.lit 18446744073709551488))] [] [] [(.not (.cmp .eq .W64 incT (.load 0 720 8)), b)]

/-- The frame's bytes that a task writes, and those before the step to the next one. -/
def tkL : List (Nat × Nat) := [(0, 32), (56, 72), (80, 184), (192, 712), (744, 1888)]
def tkL0 : List (Nat × Nat) := [(0, 32), (56, 72), (80, 176), (192, 712), (744, 1888)]

/-- A claim's tasks: the head's data, `entries`'s, the scratch, the worker's slot, the columns' words and `eqr`'s elements. -/
structure Tx where
  h : Xd
  y : EntG
  p : BitVec 64
  sl : BitVec 64
  cw : Nat → Nat → BitVec 64
  fq : Nat → F192

/-- The blocks of task `t`. -/
def Tx.q (T : Tx) (t : Nat) : Bc :=
  { y := T.y, used := T.h.used, nA := T.h.nA, p := T.p, lo := off (T.h.b 0) (192 * (16 * t * T.h.w)), hi := off (T.h.b 1) (192 * (16 * t * T.h.w)), sl := T.sl, eqP := T.h.eP, nb := T.h.nb t, t16 := 16 * t, el := T.h.el,
    ks := fun j b c ↦ scV T.h T.cw t b j c, fq := T.fq }

/-- What both parts say of the same words. -/
structure Tx.Ok (T : Tx) : Prop where
  w : T.y.s.width = T.h.w
  n : T.y.n = T.h.n
  ent : T.y.ent = T.h.ent
  form : T.y.form = T.h.form

/-- What task `t` writes. -/
def Tx.Wr (T : Tx) (x : Cx) (t : Nat) (a : BitVec 64) : Prop := (T.q t).Wt x a ∨ InRange T.p (2048 * T.h.n) a

/-- **Before task `t`**; after the last one at the claim's end. -/
structure TkSt [Host] (x : Cx) (k : Nat) (T : Tx) (stop t : Nat) (st : MachineState) : Prop where
  at' : AtX x k (if t = stop then 1357 else 49) st
  df : st.data.df = false
  r13 : reg st.data .r13 = T.h.mrc
  r15 : reg st.data .r15 = BitVec.ofNat 64 t
  rdi : reg st.data .rdi = BitVec.ofNat 64 (32 * T.h.n)
  f40 : FV x st.data 40 T.sl
  f144 : FV x st.data 144 (BitVec.ofNat 64 (128 * t))
  f152 : FV x st.data 152 (BitVec.ofNat 64 (32 * T.h.n))
  f680 : FV x st.data 680 T.h.mrc
  f688 : FV x st.data 688 (BitVec.ofNat 64 stop)
  f696 : FV x st.data 696 (off T.p 32)
  f704 : FV x st.data 704 T.p

end

public section

theorem nxt_ok : (nxtOk 49 false && nxtOk 1357 true) = true := by decide +kernel

variable [Host] {x : Cx} {k ke : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {st : MachineState} {T : Tx} {colP : Nat → BitVec 64}

set_option maxHeartbeats 800000 in
/-- **One task.** -/
theorem task_turn (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed Closure6Closure0Closure1.code k) (hpe : Placed ExpandClosure2.code ke) (H : XdMem x T.h) (C : ColMem x T.h colP T.cw) (O : T.Ok) {stop t : Nat} (ht : 16 * t < T.h.blocks)
    (hlt : t < stop) (h64 : stop < 2 ^ 57) (M : BcMem x (T.q t)) (hR : ∀ a, x.R a → st.data.dmem.get? a = x.m0.dmem.get? a) (S : TkSt x k T stop t st) {a1 a2 a3 : Nat → F192Unreduced} (c1 : ProdW st.data.dmem (off T.sl 32) a1)
    (c2 : ProdW st.data.dmem (off T.sl 416) a2) (c3 : ProdW st.data.dmem (off T.sl 800) a3) {R : MachineState → Prop}
    (cont : ∀ st', Did x (Host.addrOf (k + if t + 1 = stop then 1357 else 49)) blkCh tkL (T.Wr x t) st st' → TkSt x k T stop (t + 1) st' → (T.q t).Done (T.h.nb t) st'.data.dmem → ProdW st'.data.dmem (off T.sl 32) (accF a1 (T.q t).u1 (T.h.nb t)) →
      ProdW st'.data.dmem (off T.sl 416) (accF a2 (T.q t).u2 (T.h.nb t)) → ProdW st'.data.dmem (off T.sl 800) (accF a3 (T.q t).u3 (T.h.nb t)) → Eventually tr R st') : Eventually tr R st := by
  have A := S.at'
  rw [ite_eq_right (by omega)] at A
  have hg := A.good
  have hz := A.fsz
  have hF : ∀ a : BitVec 64, False → x.O a := fun _ h ↦ h.elim
  have qn : (T.q t).n = T.h.n := O.n
  have oP : WObj x T.p (2048 * T.h.n) := by have := M.oP; rwa [qn] at this
  have oW : ∀ a, InRange T.p (2048 * T.h.n) a → x.O a := fun a ha ↦ obj_in oP ha
  have np := H.nPos
  have nbp : 0 < T.h.nb t := by unfold Xd.nb; omega
  have Q : (T.q t).Of T.h t := ⟨rfl, O.w, O.n, O.ent, O.form, rfl, rfl, rfl, rfl⟩
  have pS : ∀ {o : Nat}, o + 384 ≤ 1184 → WObj x (off T.sl o) 384 := fun h ↦ M.oS.part (by decide) h
  -- from the width on
  have tail : ∀ s, Did x (Host.addrOf (k + 245)) blkCh tkL0 (T.Wr x t) st s → s.data.df = false → (∀ a, x.R a → s.data.dmem.get? a = x.m0.dmem.get? a) → reg s.data .rdi = BitVec.ofNat 64 (32 * T.h.n) → FV x s.data 416 T.h.fcl →
      FV x s.data 384 (BitVec.ofNat 64 (T.h.nb t * T.h.w)) → FV x s.data 608 (BitVec.ofNat 64 (T.h.nb t * T.h.w)) → FV x s.data 640 (BitVec.ofNat 64 (min T.h.blocks (16 * t + 16))) → FV x s.data 32 (T.q t).lo → FV x s.data 24 (T.q t).hi →
      FV x s.data 48 (BitVec.ofNat 64 (16 * t)) → FV x s.data 168 T.h.form → FV x s.data 136 (BitVec.ofNat 64 t) → Filled T.h T.cw T.p t (fun _ c ↦ c ∈ T.h.used) s.data.dmem → ProdW s.data.dmem (off T.sl 32) a1 → ProdW s.data.dmem (off T.sl 416) a2 →
      ProdW s.data.dmem (off T.sl 800) a3 → Eventually tr R s := by
    intro s D df R1 rdi f416 f384 f608 f640 f32 f24 f48 f168 f136 Fl p1 p2 p3
    have A1 : AtX x k 245 s := A.next D (by simp [blkCh])
    have hWr : ∀ a, T.Wr x t a → x.O a ∨ Low x a := fun a h ↦ h.elim (fun h ↦ by
      rcases h with h | h | h | h
      exacts [.inl (obj_in M.oL h), .inl (obj_in M.oH h), .inl (obj_in (M.oS.part (by decide) (by decide)) h), .inr h]) fun h ↦ .inl (oW a h)
    have fk : ∀ {o : Nat} {v : BitVec 64}, FV x st.data o v → (offL tkL0 (32 + o) && decide (o ≤ 1880)) = true → FV x s.data o v := fun h1 h2 ↦ h1.didL D hg hz hWr h2
    refine width_step hlift hpl H ht Q A1 df R1 rdi f416 f384 f608 f640 (fk S.f704 (by decide)) f32 f24 (fk S.f40 (by decide)) f48 f168 fun s2 D2 B ↦ ?_
    have lw : ∀ q' ∈ widL, q'.2 ≤ x.fsz + 8 := by rw [hz]; decide
    have R2 : ∀ a, x.R a → s2.data.dmem.get? a = x.m0.dmem.get? a := fun a ha ↦ (D2.read hg lw hF ha).trans (R1 a ha)
    have g136 : FV x s2.data 136 (BitVec.ofNat 64 t) := f136.did D2 hg hz hF (by decide)
    refine block_loop hlift hpl hpe M hg hz (a1 := a1) (a2 := a2) (a3 := a3) (T.h.nb t) 0 s2 (Nat.zero_add _) R2 B (fun _ j hj b hb c hc hcn ↦ ?_) (fun _ h ↦ absurd h (Nat.not_lt_zero _)) (Did.prodW D2 hg lw (pS (by decide)) (fun _ _ h ↦ h) p1)
      (Did.prodW D2 hg lw (pS (by decide)) (fun _ _ h ↦ h) p2) (Did.prodW D2 hg lw (pS (by decide)) (fun _ _ h ↦ h) p3) (D2.pc.trans (by rw [ite_eq_right (show ¬ 0 = (T.q t).nb from Nat.ne_of_lt nbp)])) fun s3 D3 B3 V3 p1' p2' p3' ↦ ?_
    · have hcn : c < T.h.n := qn ▸ hcn
      have b16 : b < 16 := Nat.lt_of_lt_of_le hb M.nb16
      have e : off (T.q t).p (64 * (2 * (T.q t).n * b + (T.q t).n * j) + 64 * c) = scP T.p T.h.n b j c := by
        rw [qn]
        exact congrArg (off T.p) (by omega)
      rw [e]
      exact Did.valW D2 hg lw (sc_obj oP b16 hj hcn) (fun _ _ h ↦ h) (Fl b hb c hcn hc j hj)
    -- the next task
    have A3 := B3.at'
    rw [ite_eq_left rfl] at A3
    have lB : ∀ q' ∈ blkL, q'.2 ≤ x.fsz + 8 := by rw [hz]; decide
    have g3 : ∀ {o : Nat} {v : BitVec 64}, FV x st.data o v → (offL tkL0 (32 + o) && decide (o ≤ 1880)) = true → (offL widL (32 + o) && decide (o ≤ 1880)) = true → (offL blkL (32 + o) && decide (o ≤ 1880)) = true → FV x s3.data o v := fun h1 h2 h3 h4 ↦
      ((fk h1 h2).did D2 hg hz hF h3).didL D3 hg hz (fun a h ↦ hWr a (.inl h)) h4
    have hr : Rgs x xn (fr x []) := A3.rgs (by decide) (fun r a n h ↦ by cases h) fun r h ↦ by cases h
    have t0 := A3.start (p := xn) hr ⟨rfl, trivial⟩ rfl rfl rfl (by
      simp only [xn, cx, List.mem_singleton, forall_eq]
      exact A3.rsp.trans (rsp_x x)) (fun _ hm ↦ by cases hm)
    let env := xn.env (fr x []) s3.data
    have f144 := g3 S.f144 (by decide) (by decide) (by decide)
    have e136 : (Sym.load 0 168 8).eval env = BitVec.ofNat 64 t := fv_eval A3 hr (o := 136) (g136.didL D3 hg hz (fun a h ↦ hWr a (.inl h)) (by decide)) (by decide)
    have ei : incT.eval env = BitVec.ofNat 64 (t + 1) := ev_add e136 (ev_lit 1)
    have es : (Sym.load 0 720 8).eval env = BitVec.ofNat 64 stop := fv_eval A3 hr (o := 688) (g3 S.f688 (by decide) (by decide) (by decide)) (by decide)
    have cz : (SBool.not (.cmp .eq .W64 incT (.load 0 720 8))).eval env = !decide (t + 1 = stop) := by rw [ev_not, ev_eq ei es (by omega) (by omega)]
    have ok := nxt_ok
    rw [Bool.and_eq_true] at ok
    have ok : nxtOk (if t + 1 = stop then 1357 else 49) (decide (t + 1 = stop)) = true := by
      by_cases h0 : t + 1 = stop
      · simp only [h0, ite_true, decide_true]; exact ok.2
      · simp only [h0, ite_false, decide_false]; exact ok.1
    refine PSt.toX (vc := []) (L := [(176, 184)]) (W := fun _ ↦ False) hlift hpl hr hg t0 (by simp) ok ?_ (by simp [xn]) (by simp [xn]) fun s4 D4 r4 m4 _ _ ↦ ?_
    · intro q' hq
      simp only [List.mem_singleton] at hq
      subst hq
      rw [cz]
      cases decide (t + 1 = stop) <;> decide
    have l4 : ∀ q' ∈ [(176, 184)], q'.2 ≤ x.fsz + 8 := by rw [hz]; decide
    have g4 : ∀ {o : Nat} {v : BitVec 64}, FV x st.data o v → (offL tkL0 (32 + o) && decide (o ≤ 1880)) = true → (offL widL (32 + o) && decide (o ≤ 1880)) = true → (offL blkL (32 + o) && decide (o ≤ 1880)) = true →
        (offL [(176, 184)] (32 + o) && decide (o ≤ 1880)) = true → FV x s4.data o v := fun h1 h2 h3 h4 h5 ↦ (g3 h1 h2 h3 h4).did D4 hg hz hF h5
    have mn : ∀ {pc : Int64} {ch : List Reg64} {L : List (Nat × Nat)} {V : BitVec 64 → Prop} {s s' : MachineState}, Did x pc ch L V s s' → (ch.all fun r ↦ blkCh.any (· == r)) = true → (∀ q' ∈ L, ∃ z ∈ tkL, z.1 ≤ q'.1 ∧ q'.2 ≤ z.2) → (∀ a, V a → T.Wr x t a) →
        Did x pc blkCh tkL (T.Wr x t) s s' := fun d h1 h2 h3 ↦ d.mono (fun _ h ↦ mem_ch h1 h) h2 h3
    have t2 : ∀ {pc pc' : Int64} {s s' s'' : MachineState}, Did x pc blkCh tkL (T.Wr x t) s s' → Did x pc' blkCh tkL (T.Wr x t) s' s'' → Did x pc' blkCh tkL (T.Wr x t) s s'' := fun h1 h2 ↦
      (h1.trans h2 (W'' := T.Wr x t) fun _ h ↦ h.elim id id).mono (fun r hr ↦ by simpa only [List.mem_append, or_self] using hr) (fun q hq ↦ ⟨q, hq, Nat.le_refl _, Nat.le_refl _⟩) fun _ h ↦ h
    have D' := t2 (t2 (t2 (mn D (by decide) (by decide) fun _ h ↦ h) (mn D2 (by decide) (by decide) fun _ h ↦ h.elim)) (mn D3 (by decide) (by decide) fun _ h ↦ .inl h)) (mn D4 (by decide) (by decide) fun _ h ↦ h.elim)
    have e144 : FV x s4.data 144 (BitVec.ofNat 64 (128 * (t + 1))) := by
      refine fv_of (A3.next D4 (by simp)) hr (by decide) ((m4 (.mem 0 176, .bin .sub .W64 (.load 0 176 8) (.lit 18446744073709551488)) (by simp)).trans ?_)
      refine (congrArg (BinOp.apply .sub .W64 · 18446744073709551488#64) (fv_eval A3 hr (o := 144) f144 (by decide))).trans ?_
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [Nat.mul_add, BitVec.ofNat_add, BitVec.sub_eq_add_neg]
      rfl
    have vec4 : ∀ {a : BitVec 64} {f : Nat → F192}, WObj x a 192 → VecW s3.data.dmem a f → VecW s4.data.dmem a f := fun o h ↦ Did.vecW D4 hg l4 o (fun _ _ h ↦ h) h
    refine cont s4 D' ⟨A3.next D4 (by simp), D'.df.trans S.df, (r4 (.r13, .load 0 712 8) (by simp)).trans (fv_eval A3 hr (o := 680) (g3 S.f680 (by decide) (by decide) (by decide)) (by decide)), (r4 (.r15, incT) (by simp)).trans ei,
      (r4 (.rdi, .load 0 184 8) (by simp)).trans (fv_eval A3 hr (o := 152) (g3 S.f152 (by decide) (by decide) (by decide)) (by decide)), g4 S.f40 (by decide) (by decide) (by decide) (by decide), e144, g4 S.f152 (by decide) (by decide) (by decide) (by decide),
      g4 S.f680 (by decide) (by decide) (by decide) (by decide), g4 S.f688 (by decide) (by decide) (by decide) (by decide), g4 S.f696 (by decide) (by decide) (by decide) (by decide), g4 S.f704 (by decide) (by decide) (by decide) (by decide)⟩ (fun b hb j hj c hc ↦ vec4 ?_ (V3 b hb j hj c hc))
      (Did.prodW D4 hg l4 (pS (by decide)) (fun _ _ h ↦ h) p1') (Did.prodW D4 hg l4 (pS (by decide)) (fun _ _ h ↦ h) p2') (Did.prodW D4 hg l4 (pS (by decide)) (fun _ _ h ↦ h) p3')
    have bl := blk_le (w := (T.q t).w) hb
    have wp : 0 < (T.q t).w := by omega
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact (M.oL.part (o := 192 * ((T.q t).w * b)) (m := 192 * (T.q t).w) (by omega) bl).part (by decide) (by omega)
    · exact (M.oH.part (o := 192 * ((T.q t).w * b)) (m := 192 * (T.q t).w) (by omega) bl).part (by decide) (by omega)
  -- the head
  refine task_head hlift hpl H A ht S.r13 S.r15 hR fun s1 D1 g24 g32 g384 g608 g416 g136 g48 g640 g168 hu ↦ ?_
  have l1 : ∀ q' ∈ xheadL, q'.2 ≤ x.fsz + 8 := by rw [hz]; decide
  have R1 : ∀ a, x.R a → s1.data.dmem.get? a = x.m0.dmem.get? a := fun a ha ↦ (D1.read hg l1 hF ha).trans (hR a ha)
  have di1 : reg s1.data .rdi = BitVec.ofNat 64 (32 * T.h.n) := (D1.regs _ (by simp [xheadCh])).trans S.rdi
  have p1 : ∀ {o : Nat} {u : Nat → F192Unreduced}, o + 384 ≤ 1184 → ProdW st.data.dmem (off T.sl o) u → ProdW s1.data.dmem (off T.sl o) u := fun h1 h2 ↦ Did.prodW D1 hg l1 (pS h1) (fun _ _ h ↦ h) h2
  have D1' : Did x (Host.addrOf (k + if T.h.used.length = 0 then 245 else 171)) blkCh tkL0 (T.Wr x t) st s1 := D1.mono (fun _ h ↦ mem_ch (by decide) h) (by decide) fun _ h ↦ h.elim
  by_cases h0 : T.h.used.length = 0
  · rw [ite_eq_left h0] at D1'
    exact tail s1 D1' (D1.df.trans S.df) R1 di1 g416 g384 g608 g640 g32 g24 g48 g168 g136 (fun b _ c _ hc ↦ by rw [List.length_eq_zero_iff.1 h0] at hc; cases hc) (p1 (by decide) c1) (p1 (by decide) c2) (p1 (by decide) c3)
  rw [ite_eq_right h0] at D1'
  obtain ⟨u1, u2, u3, u4, u5, u6, u7⟩ := hu h0
  have fk : ∀ {o : Nat} {v : BitVec 64}, FV x st.data o v → (offL xheadL (32 + o) && decide (o ≤ 1880)) = true → FV x s1.data o v := fun h1 h2 ↦ h1.did D1 hg hz hF h2
  refine gather hlift hpl H C oP M.aP ht (T.h.used.length - 1) 0 s1 (by omega) (A.next D1' (by simp [blkCh])) R1 ⟨u4, u6, u5, fk S.f696 (by decide), fk S.f144 (by decide), fk S.f152 (by decide), u7⟩ u1 u2 (u3.trans (BitVec.add_zero _).symm) di1
    (fun _ _ _ _ ⟨i, hi, _⟩ ↦ absurd hi (Nat.not_lt_zero _)) fun s2 D2 di2 Fl ↦ ?_
  have l2 : ∀ q' ∈ [(896, 904)], q'.2 ≤ x.fsz + 8 := by rw [hz]; decide
  have g2 : ∀ {o : Nat} {v : BitVec 64}, FV x s1.data o v → (offL [(896, 904)] (32 + o) && decide (o ≤ 1880)) = true → FV x s2.data o v := fun h1 h2 ↦ h1.did D2 hg hz oW h2
  have ps : Apart T.p (2048 * T.h.n) T.sl 1184 := by have := M.ps; rwa [qn] at this
  have p2 : ∀ {o : Nat} {u : Nat → F192Unreduced}, o + 384 ≤ 1184 → ProdW st.data.dmem (off T.sl o) u → ProdW s2.data.dmem (off T.sl o) u := fun h1 h2 ↦
    Did.prodW D2 hg l2 (pS h1) (fun u hu h ↦ apart_not ps h (in_sub M.oS.1 (by decide) h1 hu) M.oS.1 oP.1) (p1 h1 h2)
  have D12 : Did x (Host.addrOf (k + 245)) blkCh tkL0 (T.Wr x t) st s2 := (D1'.trans (D2.mono (ch' := blkCh) (L' := tkL0) (W' := T.Wr x t) (fun _ h ↦ mem_ch (by decide) h) (by decide) fun _ h ↦ .inr h) (W'' := T.Wr x t) fun _ h ↦ h.elim id id).mono
    (fun r hr ↦ by simpa only [List.mem_append, or_self] using hr) (fun q hq ↦ ⟨q, hq, Nat.le_refl _, Nat.le_refl _⟩) fun _ h ↦ h
  exact tail s2 D12 (D12.df.trans S.df) (fun a ha ↦ (D2.read hg l2 oW ha).trans (R1 a ha)) di2 (g2 g416 (by decide)) (g2 g384 (by decide)) (g2 g608 (by decide)) (g2 g640 (by decide)) (g2 g32 (by decide)) (g2 g24 (by decide)) (g2 g48 (by decide)) (g2 g168 (by decide))
    (g2 g136 (by decide)) Fl (p2 (by decide) c1) (p2 (by decide) c2) (p2 (by decide) c3)

end

end ProverAsm.Bus.X64.Table.Exp
