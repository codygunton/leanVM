module

public import ProverAsm.Bus.X64.Products.Round.Step
public import ProverAsm.Bus.X64.Products.Kit.Transcript
import ProverAsm.Bus.X64.Products.Round.Bytes
import ProverAsm.Bus.X64.Products.Round.SendFacts
import ProverAsm.Bus.X64.Products.Round.SendWalks
import all ProverAsm.Bus.X64.Products.Round.SendWalks
import ProverAsm.Bus.X64.Products.Round.WeightsFacts
import ProverAsm.Bus.X64.Products.Scalars
import ProverAsm.Bus.X64.Products.Kit.Walk
import ProverAsm.Bus.X64.Products.Kit.Stops
import ProverAsm.Bus.X64.Products.Kit.Cmp
import ProverAsm.Bus.X64.FoldWindow.Inv
import ProverAsm.Bus.X64.Kit
import ProverAsm.Bus.X64.LayoutTables.Pair.Facts
import ProverAsm.Transcript.X64Tier.Common
import ProverAsm.Transcript.X64Tier.Draw
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# The message of a round is sent and the challenge is drawn

`send`: from the head of a round (5159) to 5433, or after the last round to 5485. The code batches the three trees' messages at the combiner, sends the four coefficients with the sum of all in the place of the first, draws the
challenge and appends it to the challenges. It has room for them, so `grow_one` is not called. The one other end is a refused allocation in `add_scalar`, when the proof's `Vec` grows.
-/

namespace ProverAsm.Bus.X64.Products.Round

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement.Bus.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages
open ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame
open ProverAsm.Statement.TranscriptTier (VecHdr DuplexSpec duplexStack addScalarStack duplexed RcAt rcSize psSize addScalarSym duplexSym)
open ProverAsm.Statement.Transcript (observed sampled)
open ProverAsm.Bus.X64.Products.FoldWord (lwk_add)
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk lwk_eq)
open ProverAsm.Field.Lanes (tabV tab0 tab1)
open ProverAsm.Model.Gkr (Msg batch)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

section
variable [Host] {rt : Runtime} {S Sr Sx : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 m h0 : MachineData} {rw' : List (BitVec 64 × Nat)}
  {lines : Nat → BitVec 64 × Nat} {k : Nat} {s0 st st1 : MachineState} {Q : MachineState → Prop} {j r : Nat} {x : RoundState} {sp : Sponge} {bytes : List UInt8} {B : Bufs} {P R : Buf}
  {L : Fin 3 → TreeBufs} {ls : Fin 3 → Layer} {pv : VecHdr}

/-! ## What stays -/

/-- The held blocks before the proof's. -/
abbrev frontB (g : ProductsArgs) (B : Bufs) : List (BitVec 64 × Nat) := B.runBlocks g ++ (List.finRange 3).flatMap (B.treeBlocks g)

/-- The held blocks after the proof's. -/
abbrev backB (P R : Buf) (L : Fin 3 → TreeBufs) : List (BitVec 64 × Nat) := P.block 24 ++ R.block 24 ++ (List.finRange 3).flatMap fun t ↦ (L t).blocks

/-- The ranges of the frame that change up to the challenge: the messages together, the batched one, the challenge, the coefficients that are sent. -/
def sendL : List (Nat × Nat) := [(672, 960), (1472, 1568), (2256, 2280), (2336, 2432)]

/-- Each range of `L` is empty or in one of `sendL`. -/
def inSend (L : List (Nat × Nat)) : Bool := L.all fun r ↦ Nat.ble r.2 r.1 || sendL.any fun r' ↦ Nat.ble r'.1 r.1 && Nat.ble r.2 r'.2

/-- **What a place of this stretch has of the round's head `h0`**, with the transcript at `sp` and `bytes` and the proof in the block of `pv`. -/
structure Carry (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (g : ProductsArgs) (m0 h0 : MachineData) (B : Bufs) (P R : Buf) (L : Fin 3 → TreeBufs) (σ' : RtState)
    (lines : Nat → BitVec 64 × Nat) (pv : VecHdr) (sp : Sponge) (bytes : List UInt8) (m : MachineData) : Prop where
  kept : KeptAt rt S σ T pool wp tb cell sc (depth m0) (g.taken ++ g.ps.proofBlock) (g.regions m0) m0 σ' lines (frontB g B ++ pv.block 1 ++ backB P R L) m
  rbp : reg m .rbp = reg h0 .rbp
  r13 : reg m .r13 = reg h0 .r13
  rbx : reg m .rbx = reg h0 .rbx
  frame : FrSame m0 sendL h0.dmem m.dmem
  own : OwnSame (frontB g B ++ backB P R L) h0.dmem m.dmem
  tr : TranscriptIn σ' m.dmem (reg m0 .rdx) g.ps sp bytes pv

omit [Host] in
theorem rest_sub : ∀ b ∈ frontB g B ++ backB P R L, b ∈ frontB g B ++ pv.block 1 ++ backB P R L := fun _ hb ↦
  (List.mem_append.mp hb).elim (fun hb ↦ List.mem_append_left _ (List.mem_append_left _ hb)) (List.mem_append_right _)

omit [Host] in
theorem FrSame.send {d d' d'' : DataMem} {L1 : List (Nat × Nat)} (h : FrSame m0 sendL d d') (h' : FrSame m0 L1 d' d'') (hc : inSend L1 = true) : FrSame m0 sendL d d'' :=
  (h.trans h').mono (by
    rw [List.all_append, Bool.and_eq_true]
    exact ⟨by decide, hc⟩)

/-- **What a walk leaves alone**: the held blocks and the transcript. -/
theorem Carry.quiet (H : Home rt S σ T pool wp tb cell sc (g.taken ++ g.ps.proofBlock) rw' (g.regions m0) m0) (hps : PsIn rw' (reg m0 .rdx) g.ps)
    (h : Carry rt S σ T pool wp tb cell sc g m0 h0 B P R L σ' lines pv sp bytes m) {m' : MachineData} (hq : ∀ q, ¬ scratchRet m0 S q → m'.dmem.get? q = m.dmem.get? q) :
    OwnSame (frontB g B ++ pv.block 1 ++ backB P R L) m.dmem m'.dmem ∧ TranscriptIn σ' m'.dmem (reg m0 .rdx) g.ps sp bytes pv := by
  refine ⟨fun b hb q hq' ↦ hq q (h.kept.own_stk H hb hq'), TranscriptIn.keep h.tr (fun q ⟨b, hb, hin⟩ ↦ hq q fun hx ↦ ?_) fun b hb ↦ ProverAsm.Transcript.X64Tier.ProverStateAt.live h.tr.2 b hb⟩
  rcases ps_blocks hps hb with hb | hb
  · exact H.stk_blocks hx (inl_reg ⟨b, hb, hin⟩)
  · exact h.kept.own_stk H (List.mem_append_left _ (List.mem_append_right _ hb)) hin hx

/-- **`Carry` across a walk** that writes `L1` of the frame. -/
theorem Carry.walk (H : Home rt S σ T pool wp tb cell sc (g.taken ++ g.ps.proofBlock) rw' (g.regions m0) m0) (hps : PsIn rw' (reg m0 .rdx) g.ps)
    (h : Carry rt S σ T pool wp tb cell sc g m0 h0 B P R L σ' lines pv sp bytes m) {m' : MachineData}
    (hk : KeptAt rt S σ T pool wp tb cell sc (depth m0) (g.taken ++ g.ps.proofBlock) (g.regions m0) m0 σ' lines (frontB g B ++ pv.block 1 ++ backB P R L) m') {L1 : List (Nat × Nat)}
    (hf : FrSame m0 L1 m.dmem m'.dmem) (hc : inSend L1 = true) (hq : ∀ q, ¬ scratchRet m0 S q → m'.dmem.get? q = m.dmem.get? q) (h1 : reg m' .rbp = reg m .rbp) (h2 : reg m' .r13 = reg m .r13)
    (h3 : reg m' .rbx = reg m .rbx) : Carry rt S σ T pool wp tb cell sc g m0 h0 B P R L σ' lines pv sp bytes m' :=
  have a := h.quiet H hps hq
  ⟨hk, h1.trans h.rbp, h2.trans h.r13, h3.trans h.rbx, FrSame.send h.frame hf hc, h.own.trans (a.1.sub rest_sub), a.2⟩

/-! ## The batched message -/

/-- The combiner and the table in the vectors, and zero in XMM3. -/
structure Vecs (m : MachineData) (l : E) : Prop where
  mm0 : Vec2 (m.zmms.get512 .mm0) (lwk 0 l) (lwk 1 l)
  mm1 : Vec2 (m.zmms.get512 .mm1) (lwk 2 l ^^^ lwk 0 l) (lwk 2 l ^^^ lwk 1 l)
  mm2 : Vec2 (m.zmms.get512 .mm2) (lwk 2 l) (lwk 0 l ^^^ lwk 1 l)
  mm3 : Vec2 (m.zmms.get512 .mm3) 0 0
  mm11 : Vec2 (m.zmms.get512 .mm11) (BitVec.ofNat 64 tab0) (BitVec.ofNat 64 tab1)

/-- The combiner's limbs and the zero at their ghosts. -/
structure VecVars (env : Env) (l : E) : Prop where
  v21 : env.vars 21 = lwk 0 l
  v22 : env.vars 22 = lwk 1 l
  v23 : env.vars 23 = lwk 2 l
  v24 : env.vars 24 = 0
  v25 : env.vars 25 = 0

theorem Vecs.ok {env : Env} {l : E} (h : Vecs m l) (e : VecVars env l) : ∀ p ∈ (RegMm.mm3, [Sym.var 24, Sym.var 25]) :: Send.lamV, VecOk env p.2 (m.zmms.get512 p.1) := by
  intro p hp
  simp only [Send.lamV, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact h.mm3.ok e.v24 e.v25
  · exact h.mm0.ok e.v21 e.v22
  · exact h.mm1.ok (by simp only [Sym.eval, ProverAsm.Bus.X64.ProductsInto.Kernel.xor64, e.v23, e.v21]) (by simp only [Sym.eval, ProverAsm.Bus.X64.ProductsInto.Kernel.xor64, e.v23, e.v22])
  · exact h.mm2.ok e.v23 (by simp only [Sym.eval, ProverAsm.Bus.X64.ProductsInto.Kernel.xor64, e.v21, e.v22])
  · exact h.mm11.ok rfl rfl

theorem Vecs.of {env : Env} {l : E} {S0 : SState} {c : Nat} (e : VecVars env l) (hk : Keeps S0 c) (hm : Match env S0 m) : Vecs m l := by
  have a : ∀ p ∈ Send.lamV, VecOk env p.2 (m.zmms.get512 p.1) := fun p hp ↦ hm.vregs _ _ (hk.lam p hp)
  have b3 := Vec2.of (hm.vregs _ _ hk.mm3)
  have b0 := Vec2.of (a (.mm0, [.var 21, .var 22]) (by simp [Send.lamV]))
  have b1 := Vec2.of (a (.mm1, [.bin .xor .W64 (.var 23) (.var 21), .bin .xor .W64 (.var 23) (.var 22)]) (by simp [Send.lamV]))
  have b2 := Vec2.of (a (.mm2, [.var 23, .bin .xor .W64 (.var 21) (.var 22)]) (by simp [Send.lamV]))
  have b11 := Vec2.of (a (.mm11, [.lit tab0, .lit tab1]) (by simp [Send.lamV, tabV]))
  simp only [Sym.eval, ProverAsm.Bus.X64.ProductsInto.Kernel.xor64, e.v21, e.v22, e.v23, e.v24, e.v25] at b0 b1 b2 b3 b11
  exact ⟨b0, b1, b2, b3, b11⟩

/-- The coefficient `c` of the batched message is at its place. -/
def CoeffAt (m0 : MachineData) (o : Nat) (v : E) (m : MachineData) : Prop := ∀ l < 3, FW m0 m (o + 8 * l) (lwk l v).toNat

omit [Host] in
theorem CoeffAt.keep {o : Nat} {v : E} {m m' : MachineData} {L1 : List (Nat × Nat)} (h : CoeffAt m0 o v m) (hf : FrSame m0 L1 m.dmem m'.dmem) (hc : clear L1 o 24 = true) (ho : o + 24 ≤ 3072) : CoeffAt m0 o v m' := fun l hl ↦ by
  have a := hf.ag hc ho
  refine Ag.word (h l hl) fun i hi ↦ ?_
  have := a (8 * l + i) (by omega)
  rwa [← gf_add, show o + (8 * l + i) = o + 8 * l + i by omega, gf_add] at this

/-- **The head of the turn `j`** (5277): the three messages are at 672, and the coefficients before `j` are batched, at 1472. -/
structure TurnAt (m0 : MachineData) (M : Fin 3 → Msg) (l : E) (j : Nat) (m : MachineData) : Prop where
  vecs : Vecs m l
  rax : reg m .rax = 0
  rcx : reg m .rcx = BitVec.ofNat 64 (24 * j)
  words : ∀ (t : Fin 3) (c : Fin 4), CoeffAt m0 (672 + 96 * t.val + 24 * c.val) (M t c) m
  done : ∀ c : Fin 4, c.val < j → CoeffAt m0 (1472 + 24 * c.val) (batch M l c) m

/-- The ghosts of both halves of a turn. -/
abbrev turnGhosts (m : MachineData) (l a b : E) : List (BitVec 64) :=
  [reg m .rbp, reg m .r13, reg m .rbx, lwk 0 l, lwk 1 l, lwk 2 l, 0, 0, 0, 0, 0, 0, lwk 0 a, lwk 1 a, lwk 2 a, lwk 0 b, lwk 1 b, lwk 2 b]

omit [Host] in
theorem batch_eq (M : Fin 3 → Msg) (l : E) (c : Fin 4) : batch M l c = M 0 c + l * (M 1 c + l * M 2 c) := by
  simp [batch]

/-- **A turn of the loop that batches the messages.** -/
theorem turn_step (H : Home rt S σ T pool wp tb cell sc (g.taken ++ g.ps.proofBlock) rw' (g.regions m0) m0) (hps : PsIn rw' (reg m0 .rdx) g.ps) (hp : Placed productsCode k) {M : Fin 3 → Msg} {l : E} {j : Nat} (hj : j < 4)
    (h : Carry rt S σ T pool wp tb cell sc g m0 h0 B P R L σ' lines pv sp bytes st.data) (ht : TurnAt m0 M l j st.data) (hpc : st.pc = Host.addrOf (k + 5277)) (hs : Reaches s0 st)
    (cont : ∀ st', st'.pc = Host.addrOf (k + if j = 3 then 5370 else 5277) → Carry rt S σ T pool wp tb cell sc g m0 h0 B P R L σ' lines pv sp bytes st'.data → TurnAt m0 M l (j + 1) st'.data → Reaches s0 st' →
      Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have hdp := H.depth
  let c : Fin 4 := ⟨j, hj⟩
  have hg0 : gf m0 0 = rspOf m0 - BitVec.ofNat 64 (depth m0) := H.gf0
  obtain ⟨S1, hw1, K1⟩ := turn_leaf j hj
  obtain ⟨S2, hw2, K2⟩ := half_leaf j hj
  have hrs : (Send.turn j).regions (ghosts m0 (turnGhosts st.data l (M 2 c) (M 1 c))) = frameReg m0 :: [] := rfl
  have hv1 : VecVars ((Send.turn j).envAt k (ghosts m0 (turnGhosts st.data l (M 2 c) (M 1 c))) st.data) l := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have w2 := ht.words 2 c
  have w1 := ht.words 1 c
  have w0 := ht.words 0 c
  refine tmpl_walk H h.kept hp hw1 hrs (fun _ hr ↦ by cases hr) .nil hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun _ hp' ↦ by cases hp') (fun _ hp' ↦ by cases hp') (ht.vecs.ok hv1) (fun _ hp' ↦ by cases hp') ⟨trivial, trivial⟩ hs
    ⟨fun st1 hl1 hs1 ↦ ?_, trivial⟩
  · simp only [Send.turn, Send.cut, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with (rfl | rfl | rfl | rfl) | rfl | rfl
    · exact (h.kept.rsp.trans hg0.symm).trans (frame_ptr H hrs 0).symm
    · rfl
    · rfl
    · rfl
    · exact ht.rcx
    · exact ht.rax
  · simp only [Send.turn, Send.cut, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact frame_in H hrs (ByteWord.of (w2 0 (by decide)) rfl)
    · exact frame_in H hrs (ByteWord.of (show FW m0 st.data (872 + 24 * j) _ from (show 672 + 96 * 2 + 24 * j + 8 * 1 = 872 + 24 * j by omega) ▸ w2 1 (by decide)) rfl)
    · exact frame_in H hrs (ByteWord.of (show FW m0 st.data (880 + 24 * j) _ from (show 672 + 96 * 2 + 24 * j + 8 * 2 = 880 + 24 * j by omega) ▸ w2 2 (by decide)) rfl)
    · exact frame_in H hrs (ByteWord.of (w1 0 (by decide)) rfl)
    · exact frame_in H hrs (ByteWord.of (show FW m0 st.data (776 + 24 * j) _ from (show 672 + 96 * 1 + 24 * j + 8 * 1 = 776 + 24 * j by omega) ▸ w1 1 (by decide)) rfl)
    · exact frame_in H hrs (ByteWord.of (show FW m0 st.data (784 + 24 * j) _ from (show 672 + 96 * 1 + 24 * j + 8 * 2 = 784 + 24 * j by omega) ▸ w1 2 (by decide)) rfl)
  obtain ⟨hk1, hf1, hq1⟩ := tmpl_leaf H h.kept hrs (fun _ hr ↦ by cases hr) .nil hl1 K1.keeps.rsp (f' := depth m0) (by omega) K1.writes (fun _ hp' ↦ by cases hp')
  have q1 : ∀ q, ¬ scratchRet m0 S q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ hq1 q hq fun _ hp' ↦ by cases hp'
  have c1 := h.walk H hps hk1 hf1 (by decide) q1 (tmpl_reg hl1 K1.keeps.rbp) (tmpl_reg hl1 K1.keeps.r13) (tmpl_reg hl1 K1.keeps.rbx)
  have hY : ∀ i < 3, (combS i).eval ((Send.turn j).envAt k (ghosts m0 (turnGhosts st.data l (M 2 c) (M 1 c))) st.data) = lwk i l := fun i hi ↦ by interval_cases i <;> rfl
  have hD : ∀ i < 3, (thirdS i).eval ((Send.turn j).envAt k (ghosts m0 (turnGhosts st.data l (M 2 c) (M 1 c))) st.data) = lwk i (M 2 c) := fun i hi ↦ by
    unfold thirdS
    simp only [Sym.eval, ProverAsm.Bus.X64.ProductsInto.Kernel.xor64]
    interval_cases i <;> exact BitVec.xor_zero
  have e0 := fold_limb K1.fold.1 (by decide) (a := M 1 c) rfl hY hD
  have e1 := fold_limb K1.fold.2.1 (by decide) (a := M 1 c) rfl hY hD
  have e2 := fold_limb K1.fold.2.2 (by decide) (a := M 1 c) rfl hY hD
  -- The second half.
  let a : E := M 1 c + l * M 2 c
  have hrs2 : (Send.half j).regions (ghosts m0 (turnGhosts st1.data l a (M 0 c))) = frameReg m0 :: [] := rfl
  have hv2 : VecVars ((Send.half j).envAt k (ghosts m0 (turnGhosts st1.data l a (M 0 c))) st1.data) l := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have v1 := Vecs.of hv1 K1.keeps hl1.1
  have z0 := w0.keep hf1 rfl (by show 672 + 96 * 0 + 24 * j + 24 ≤ 3072; omega)
  refine tmpl_walk H hk1 hp hw2 hrs2 (fun _ hr ↦ by cases hr) .nil hl1.2.2 (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun _ hp' ↦ by cases hp') (fun _ hp' ↦ by cases hp') (fun p hp' ↦ ?_) (fun _ hp' ↦ by cases hp')
    ⟨trivial, trivial⟩ hs1 ⟨fun st2 hl2 hs2 ↦ ?_, trivial⟩
  · simp only [Send.half, Send.cut, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with (rfl | rfl | rfl | rfl) | rfl | rfl | rfl
    · exact (hk1.rsp.trans hg0.symm).trans (frame_ptr H hrs2 0).symm
    · rfl
    · rfl
    · rfl
    · exact tmpl_reg hl1 K1.keeps.rcx
    · exact tmpl_reg hl1 K1.keeps.rax
    · exact (tmpl_reg hl1 K1.rdi).trans e2
  · simp only [Send.half, Send.cut, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl
    · exact frame_in H hrs2 (ByteWord.of (z0 0 (by decide)) rfl)
    · exact frame_in H hrs2 (ByteWord.of (show FW m0 st1.data (680 + 24 * j) _ from (show 672 + 96 * 0 + 24 * j + 8 * 1 = 680 + 24 * j by omega) ▸ z0 1 (by decide)) rfl)
    · exact frame_in H hrs2 (ByteWord.of (show FW m0 st1.data (688 + 24 * j) _ from (show 672 + 96 * 0 + 24 * j + 8 * 2 = 688 + 24 * j by omega) ▸ z0 2 (by decide)) rfl)
  · rcases List.mem_cons.mp hp' with rfl | hp'
    · have b := Vec2.of (hl1.1.vregs _ _ K1.mm4)
      rw [e0, e1] at b
      exact b.ok rfl rfl
    · exact v1.ok hv2 p hp'
  obtain ⟨hk2, hf2, hq2⟩ := tmpl_leaf H hk1 hrs2 (fun _ hr ↦ by cases hr) .nil hl2 K2.keeps.rsp (f' := depth m0) (by omega) K2.writes
    (fun p hp' ↦ by rw [List.mem_singleton.mp hp']; exact .inl ⟨rfl, by show 1472 + 24 * j + 32 ≤ 3080; omega⟩)
  have q2 : ∀ q, ¬ scratchRet m0 S q → st2.data.dmem.get? q = st1.data.dmem.get? q := fun q hq ↦ hq2 q hq fun p hp' hne ↦ absurd (by rw [List.mem_singleton.mp hp']) hne
  have hY2 : ∀ i < 3, (combS i).eval ((Send.half j).envAt k (ghosts m0 (turnGhosts st1.data l a (M 0 c))) st1.data) = lwk i l := fun i hi ↦ by interval_cases i <;> rfl
  have hD2 : ∀ i < 3, (partS i).eval ((Send.half j).envAt k (ghosts m0 (turnGhosts st1.data l a (M 0 c))) st1.data) = lwk i a := fun i hi ↦ by interval_cases i <;> rfl
  have hA2 : ∀ i < 3, ((Send.half j).envAt k (ghosts m0 (turnGhosts st1.data l a (M 0 c))) st1.data).vars (33 + i) = lwk i (M 0 c) := fun i hi ↦ by interval_cases i <;> rfl
  have hl3 : frOf [(0, 1472 + 24 * j + 8, 1472 + 24 * j + 32)] = [(1472 + 24 * j, 1472 + 24 * j + 24)] := by
    show [(1472 + 24 * j + 8 - 8, 1472 + 24 * j + 32 - 8)] = _
    rw [show 1472 + 24 * j + 8 - 8 = 1472 + 24 * j by omega, show 1472 + 24 * j + 32 - 8 = 1472 + 24 * j + 24 by omega]
  rw [hl3] at hf2
  have hin : ∀ j < 4, inSend [(1472 + 24 * j, 1472 + 24 * j + 24)] = true := by decide
  have cl : ∀ o, (o + 24 ≤ 1472 + 24 * j ∨ 1472 + 24 * j + 24 ≤ o) → clear [(1472 + 24 * j, 1472 + 24 * j + 24)] o 24 = true := fun o ho ↦ by
    simp only [clear, List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true, Nat.ble_eq]
    exact ho
  refine cont st2 hl2.2.2 (c1.walk H hps hk2 hf2 (hin j hj) q2 (tmpl_reg hl2 K2.keeps.rbp) (tmpl_reg hl2 K2.keeps.r13) (tmpl_reg hl2 K2.keeps.rbx))
    ⟨Vecs.of hv2 K2.keeps hl2.1, tmpl_reg hl2 K2.keeps.rax, tmpl_reg hl2 K2.keeps.rcx, fun t c' ↦ ?_, fun c' hc' ↦ ?_⟩ hs2
  · have a1 := t.isLt
    have a2 := c'.isLt
    exact ((ht.words t c').keep hf1 rfl (by omega)).keep hf2 (cl _ (.inl (by omega))) (by omega)
  · by_cases hcj : c'.val < j
    · have a2 := c'.isLt
      exact ((ht.done c' hcj).keep hf1 rfl (by omega)).keep hf2 (cl _ (.inl (by omega))) (by omega)
    · have hcv : c'.val = j := by omega
      have hcc : c' = c := Fin.ext hcv
      rw [hcc]
      intro i hi
      have := tmpl_word H hrs2 hl2 (K2.word i hi)
      rw [fold_limb (K2.fold i hi) hi (a := M 0 c) (hA2 i hi) hY2 hD2] at this
      rw [batch_eq]
      exact this

/-! ## The start -/

/-- The ghosts at the round's head: the combiner, the address of the reduction's table, the messages' limbs. -/
def headGhosts (m : MachineData) (l : E) (a : BitVec 64) (M : Fin 3 → Msg) : List (BitVec 64) :=
  [reg m .rbp, reg m .r13, reg m .rbx, lwk 0 l, lwk 1 l, lwk 2 l, a, 0, 0, 0, 0, 0] ++ (List.range 36).map fun i ↦ lwk (i % 3) (M ⟨i / 12 % 3, Nat.mod_lt _ (by decide)⟩ ⟨i / 3 % 4, Nat.mod_lt _ (by decide)⟩)

omit [Host] in
theorem head_var {l : E} {a : BitVec 64} {M : Fin 3 → Msg} {i : Nat} (hi : i < 36) :
    ghosts m0 (headGhosts m l a M) (30 + i) = lwk (i % 3) (M ⟨i / 12 % 3, Nat.mod_lt _ (by decide)⟩ ⟨i / 3 % 4, Nat.mod_lt _ (by decide)⟩) := by
  unfold ghosts headGhosts
  rw [ite_eq_right (by omega), List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
  simp only [List.length_cons, List.length_nil, List.getElem?_map]
  rw [show 30 + i - 18 - (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = i by omega, List.getElem?_range hi]
  rfl

omit [Host] in
theorem nib_word : ∀ u < 2, ∀ i < 8, reduceNibbles[8 * u + i]? = some (Sym.byteOf (BitVec.ofNat 64 ([tab0, tab1].getD u 0)) i) := by decide +kernel

omit [Host] in
theorem offs_eq : Send.offs = messageOff := rfl

omit [Host] in
/-- The limb's number is the word's. -/
theorem lwk_nat (v : E) {l : Nat} (hl : l < 3) : (lwk l v).toNat = (v.limb ⟨l, hl⟩).lane.toNat := by rw [lwk_eq hl]; rfl

/-- **The round's start**: the messages are put together and the combiner is in the vectors. -/
theorem start_step (H : Home rt S σ T pool wp tb cell sc (g.taken ++ g.ps.proofBlock) rw' (g.regions m0) m0) (hps : PsIn rw' (reg m0 .rdx) g.ps) (hp : Placed productsCode k)
    (Rt : RoAt S σ T pool wp tb cell sc (g.taken ++ g.ps.proofBlock) rw' m0 (tableRegions [(".LCPI384_6", reduceNibbles)])) (hT : TablesAt m0 S [(".LCPI384_6", reduceNibbles)])
    (h : Carry rt S σ T pool wp tb cell sc g m0 h0 B P R L σ' lines pv sp bytes st.data) {f : GkrFold} {l : E} (hM : MessagesAt m0 f st.data) (hl : EsAt st.data.dmem (gf m0 2816) [l])
    (hpc : st.pc = Host.addrOf (k + 5159)) (hs : Reaches s0 st)
    (cont : ∀ st', st'.pc = Host.addrOf (k + 5277) → Carry rt S σ T pool wp tb cell sc g m0 h0 B P R L σ' lines pv sp bytes st'.data → TurnAt m0 (roundMessages f) l 0 st'.data → Reaches s0 st' →
      Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have hdp := H.depth
  have hS := H.room
  have hg0 : gf m0 0 = rspOf m0 - BitVec.ofNat 64 (depth m0) := H.gf0
  let a : BitVec 64 := (Kraken.label! ".LCPI384_6").toBitVec
  have hmem : (a, 16) ∈ tableRegions [(".LCPI384_6", reduceNibbles)] := List.mem_singleton_self _
  have hnow := fun q (hq : InRange a 16 q) ↦ Rt.now H h.kept ⟨_, hmem, hq⟩
  have htab := hT (".LCPI384_6", reduceNibbles) (List.mem_singleton_self _)
  have hrs : Send.start.regions (ghosts m0 (headGhosts st.data l a (roundMessages f))) = frameReg m0 :: [(a, 16)] := rfl
  have hseen : ∀ r ∈ [(a, 16)], Seen S m0 st.data.dmem r := fun r hr ↦ by
    rw [List.mem_singleton.mp hr]
    exact ⟨Nat.succ_pos _, (Rt.off _ hmem).1, fun i hi ↦ (hnow _ (inRange_lt' hi)).2.1, fun q hq ↦ (hnow q hq).2.2.2.2.2⟩
  have hpw : [(a, 16)].Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := List.pairwise_singleton _ _
  have hv : VecVars (Send.start.envAt k (ghosts m0 (headGhosts st.data l a (roundMessages f))) st.data) l → True := fun _ ↦ trivial
  have cw : ∀ i < 3, ByteWord st.data.dmem (gf m0 (2816 + 8 * i)) 8 (lwk i l) := fun i hi ↦ by
    have := limb_word hl ⟨i, hi⟩
    rw [show off (gf m0 2816) (8 * (⟨i, hi⟩ : Fin 3).val) = gf m0 (2816 + 8 * i) from (gf_add m0 2816 (8 * i)).symm] at this
    rwa [lwk_eq hi]
  have tw : ∀ u < 2, ByteWord st.data.dmem (a + BitVec.ofNat 64 (8 * u)) 8 (BitVec.ofNat 64 ([tab0, tab1].getD u 0)) := fun u hu i hi ↦ by
    have hlt : 8 * u + i < reduceNibbles.length := by show _ < 16; omega
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, (hnow _ (inRange_lt' (by omega))).1]
    refine (htab.1.1 (8 * u + i) hlt).trans ?_
    rw [← List.getElem?_eq_getElem]
    exact nib_word u hu i hi
  refine tmpl_walk H h.kept hp Send.wStart hrs hseen hpw hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun p hp' ↦ ?_) (fun _ hp' ↦ by cases hp') (fun _ hp' ↦ by cases hp') (fun p hp' ↦ ?_) ⟨trivial, trivial⟩ hs
    ⟨fun st1 hl1 hs1 ↦ ?_, trivial⟩
  · simp only [Send.start, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl
    · exact (h.kept.rsp.trans hg0.symm).trans (frame_ptr H hrs 0).symm
    · rfl
    · rfl
    · rfl
  · simp only [Send.start, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with (rfl | rfl | rfl | rfl | rfl) | hw'
    · exact frame_in H hrs (cw 0 (by decide))
    · exact frame_in H hrs (cw 1 (by decide))
    · exact frame_in H hrs (cw 2 (by decide))
    · rw [base_at (i := 0) hrs rfl]
      exact tw 0 (by decide)
    · rw [base_at (i := 0) hrs rfl]
      exact tw 1 (by decide)
    · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hw'
      have hi36 : i < 36 := hi
      refine frame_in H hrs (o := Send.offs[i]) (ByteWord.of (x := (lwk (i % 3) (roundMessages f ⟨i / 12 % 3, Nat.mod_lt _ (by decide)⟩ ⟨i / 3 % 4, Nat.mod_lt _ (by decide)⟩)).toNat) ?_ (congrArg BitVec.toNat (head_var hi36)))
      rw [lwk_nat _ (Nat.mod_lt _ (by decide))]
      have := hM ⟨i / 12 % 3, Nat.mod_lt _ (by decide)⟩ ⟨i / 3 % 4, Nat.mod_lt _ (by decide)⟩ ⟨i % 3, Nat.mod_lt _ (by decide)⟩
      have e : 12 * (i / 12 % 3) + 3 * (i / 3 % 4) + i % 3 = i := by omega
      simp only [e] at this
      rw [List.getD_eq_getElem?_getD, show messageOff[i]? = some Send.offs[i] from List.getElem?_eq_getElem hi, Option.getD_some] at this
      exact this
  · rw [List.mem_singleton.mp hp']
    exact base_at (i := 0) hrs rfl
  · simp only [Send.start, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · show (BinOp.apply .and .W64 ((Send.start.envAt k _ st.data).base 1 + BitVec.ofInt 64 0) (BitVec.ofNat 64 15)).toNat < 1
      rw [base_at (i := 0) hrs rfl, Lin.and_apply, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero, BitVec.toNat_and, show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
      have h16 : a.toNat % 16 = 0 := htab.1.2
      show a.toNat % 2 ^ 4 < 1
      omega
    · exact frame_bound H (show (Send.start.envAt k _ st.data).regions[0]? = some (frameBase m0, 3080) from rfl) (by decide) (by decide) (by decide)
  have g1 : Send.wStart.S0.reg .rsp = some (.ptr 0 (8 : Nat)) := by decide +kernel
  have hw1 : writesWithin Send.wStart.S0 [(0, 680, 968)] = true := by decide +kernel
  obtain ⟨hk1, hf1, hq1⟩ := tmpl_leaf H h.kept hrs hseen hpw hl1 g1 (f' := depth m0) (by omega) hw1 (fun p hp' ↦ by rw [List.mem_singleton.mp hp']; exact .inl ⟨rfl, by decide⟩)
  have q1 : ∀ q, ¬ scratchRet m0 S q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ hq1 q hq fun p hp' hne ↦ absurd (by rw [List.mem_singleton.mp hp']) hne
  have c1 := h.walk H hps hk1 hf1 (by decide) q1 (tmpl_reg hl1 (show Send.wStart.S0.reg .rbp = some (.var 18) by decide +kernel)) (tmpl_reg hl1 (show Send.wStart.S0.reg .r13 = some (.var 19) by decide +kernel))
    (tmpl_reg hl1 (show Send.wStart.S0.reg .rbx = some (.var 20) by decide +kernel))
  have e := start_leaf
  have b0 := Vec2.of (hl1.1.vregs _ _ (show Send.wStart.S0.vreg .mm0 = some [.var 21, .var 22] by decide +kernel))
  have b1 := Vec2.of (hl1.1.vregs _ _ (show Send.wStart.S0.vreg .mm1 = some [.bin .xor .W64 (.var 23) (.var 21), .bin .xor .W64 (.var 23) (.var 22)] by decide +kernel))
  have b2 := Vec2.of (hl1.1.vregs _ _ (show Send.wStart.S0.vreg .mm2 = some [.var 23, .bin .xor .W64 (.var 22) (.var 21)] by decide +kernel))
  have b3 := Vec2.of (hl1.1.vregs _ _ (show Send.wStart.S0.vreg .mm3 = some [laneS Send.wStart.S0 .mm3 0, laneS Send.wStart.S0 .mm3 1] by decide +kernel))
  have b11 := Vec2.of (hl1.1.vregs _ _ (show Send.wStart.S0.vreg .mm11 = some [.lit tab0, .lit tab1] by decide +kernel))
  rw [cv_eval e.1, cv_eval e.2.1] at b3
  simp only [Sym.eval, ProverAsm.Bus.X64.ProductsInto.Kernel.xor64] at b1 b2
  have b2' : Vec2 (st1.data.zmms.get512 .mm2) (lwk 2 l) (lwk 0 l ^^^ lwk 1 l) := ⟨b2.low, b2.high.trans (BitVec.xor_comm _ _), b2.rest⟩
  refine cont st1 hl1.2.2 c1 ⟨⟨b0, b1, b2', b3, b11⟩, (tmpl_reg hl1 (show Send.wStart.S0.reg .rax = some (regS Send.wStart.S0 .rax) by decide +kernel)).trans (cv_eval e.2.2),
    tmpl_reg hl1 (show Send.wStart.S0.reg .rcx = some (.lit 0) by decide +kernel), fun t c i hi ↦ ?_, fun c hc ↦ absurd hc (Nat.not_lt_zero _)⟩ hs1
  have a1 := t.isLt
  have a2 := c.isLt
  have hu : 12 * t.val + 3 * c.val + i < 36 := by omega
  have hword : ∀ u < 36, hasWord Send.start Send.wStart.S0 0 (672 + 8 * u + 8) (.var (30 + u)) = true := by decide +kernel
  have := tmpl_word H hrs hl1 (hword _ hu)
  rw [show (Sym.var (30 + (12 * t.val + 3 * c.val + i))).eval _ = ghosts m0 (headGhosts st.data l a (roundMessages f)) (30 + (12 * t.val + 3 * c.val + i)) from rfl, head_var hu,
    show 672 + 8 * (12 * t.val + 3 * c.val + i) = 672 + 96 * t.val + 24 * c.val + 8 * i by omega] at this
  have e1 : (12 * t.val + 3 * c.val + i) % 3 = i := by omega
  have e2 : (12 * t.val + 3 * c.val + i) / 12 % 3 = t.val := by omega
  have e3 : (12 * t.val + 3 * c.val + i) / 3 % 4 = c.val := by omega
  simp only [e1, e2, e3] at this
  exact this

/-- **The message is batched**: from the round's head to 5370. -/
theorem batch_run (H : Home rt S σ T pool wp tb cell sc (g.taken ++ g.ps.proofBlock) rw' (g.regions m0) m0) (hps : PsIn rw' (reg m0 .rdx) g.ps) (hp : Placed productsCode k)
    (Rt : RoAt S σ T pool wp tb cell sc (g.taken ++ g.ps.proofBlock) rw' m0 (tableRegions [(".LCPI384_6", reduceNibbles)])) (hT : TablesAt m0 S [(".LCPI384_6", reduceNibbles)])
    (h : Carry rt S σ T pool wp tb cell sc g m0 h0 B P R L σ' lines pv sp bytes st.data) {f : GkrFold} {l : E} (hM : MessagesAt m0 f st.data) (hl : EsAt st.data.dmem (gf m0 2816) [l])
    (hpc : st.pc = Host.addrOf (k + 5159)) (hs : Reaches s0 st)
    (cont : ∀ st', st'.pc = Host.addrOf (k + 5370) → Carry rt S σ T pool wp tb cell sc g m0 h0 B P R L σ' lines pv sp bytes st'.data → (∀ c : Fin 4, CoeffAt m0 (1472 + 24 * c.val) (batch (roundMessages f) l c) st'.data) →
      Reaches s0 st' → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st :=
  start_step H hps hp Rt hT h hM hl hpc hs fun _ p1 c1 t1 s1 ↦ turn_step H hps hp (by decide) c1 t1 p1 s1 fun _ p2 c2 t2 s2 ↦ turn_step H hps hp (by decide) c2 t2 p2 s2 fun _ p3 c3 t3 s3 ↦
    turn_step H hps hp (by decide) c3 t3 p3 s3 fun _ p4 c4 t4 s4 ↦ turn_step H hps hp (by decide) c4 t4 p4 s4 fun _ p5 c5 t5 s5 ↦ cont _ p5 c5 (fun c ↦ t5.done c c.isLt) s5

/-! ## The coefficients are sent -/

omit [Host] in
theorem add_called : (calls.any fun c ↦ c.2 == some addScalarSym) = true := by decide +kernel

omit [Host] in
theorem add_plain : addScalarSym ∉ stopEntries ∧ '@' ∉ addScalarSym.toList := by decide +kernel

/-- **A call of `add_scalar`** for the coefficient `e` of `cs`, which are at 2336. The walk from `st` to the call wrote `L1` of the frame. -/
theorem add_call (H : Home rt S σ T pool wp tb cell sc (g.taken ++ g.ps.proofBlock) rw' (g.regions m0) m0) (hps : PsIn rw' (reg m0 .rdx) g.ps) (hadd : AddScalarAbort rt Sx) (hSx : addScalarStack Sx + 3184 ≤ S)
    (Rc : RoAt S σ T pool wp tb cell sc (g.taken ++ g.ps.proofBlock) rw' m0 [(TranscriptTier.rcAddr, rcSize)]) (hrc : RcAt m0.dmem) (h : Carry rt S σ T pool wp tb cell sc g m0 h0 B P R L σ' lines pv sp bytes st.data)
    (hk1 : KeptAt rt S σ T pool wp tb cell sc (depth m0 + 8) (g.taken ++ g.ps.proofBlock) (g.regions m0) m0 σ' lines (frontB g B ++ pv.block 1 ++ backB P R L) st1.data) {L1 : List (Nat × Nat)}
    (hf1 : FrSame m0 L1 st.data.dmem st1.data.dmem) (hL1 : inSend L1 = true) (hq1 : ∀ q, ¬ scratchRet m0 S q → st1.data.dmem.get? q = st.data.dmem.get? q) (hpc : st1.pc = Kraken.label! addScalarSym)
    {cs : List E} (hcs : EsAt st1.data.dmem (gf m0 2336) cs) (hcl : cs.length = 4) {e : Nat} (he : e < cs.length) (hdi : reg st1.data .rdi = reg m0 .rdx) (hsi : reg st1.data .rsi = gf m0 (2336 + 24 * e))
    (hlen : (g.ps.proof ++ bytes).length < 2 ^ 61) (h1 : reg st1.data .rbp = reg st.data .rbp) (h2 : reg st1.data .r13 = reg st.data .r13) (h3 : reg st1.data .rbx = reg st.data .rbx) (h4 : reg st1.data .r14 = reg m0 .rdx)
    (hs : Reaches s0 st1)
    (cont : ∀ st' σ'' pv', st'.pc = retOf st1.data → Carry rt S σ T pool wp tb cell sc g m0 h0 B P R L σ'' lines pv' (observed sp cs[e]) (bytes ++ cs[e].toBytes) st'.data → EsAt st'.data.dmem (gf m0 2336) cs →
      reg st'.data .r14 = reg m0 .rdx → Reaches s0 st' → Eventually (step1 Host.exe) (fun st ↦ Q st ∨ ProductsRefused k s0 st) st') : Eventually (step1 Host.exe) (fun st ↦ Q st ∨ ProductsRefused k s0 st) st1 := by
  have a := h.quiet H hps hq1
  have hx : BytesAt st1.data.dmem (gf m0 (2336 + 24 * e)) cs[e].toBytes := by
    have := (es_one hcs he).2
    rw [gf_add]
    simpa using this
  refine add_scalar_step H hadd hSx Rc hrc hps hk1 hpc hdi hsi (by omega) hx hlen a.2 hs (fun st' s1 h ↦ .inr (sub_stop add_called add_plain hs hpc s1 h)) fun st' σ'' pv' hk2 ha hT ↦ ?_
  refine cont st' σ'' pv' ha.pc ⟨hk2, ((ha.regs .rbp rfl).trans h1).trans h.rbp, ((ha.regs .r13 rfl).trans h2).trans h.r13, ((ha.regs .rbx rfl).trans h3).trans h.rbx, FrSame.send h.frame (hf1.trans ha.frame) ?_,
    (h.own.trans (a.1.sub rest_sub)).trans ha.blocks, hT⟩ (Ag.es hcs (by rw [hcl]; exact ha.frame.ag rfl (by decide))) ((ha.regs .r14 rfl).trans h4) ha.reach
  rw [List.append_nil]
  exact hL1

/-- **One more coefficient is sent**: from the return of a call of `add_scalar` to the return of the next. -/
theorem next_call (H : Home rt S σ T pool wp tb cell sc (g.taken ++ g.ps.proofBlock) rw' (g.regions m0) m0) (hps : PsIn rw' (reg m0 .rdx) g.ps) (hp : Placed productsCode k) (hadd : AddScalarAbort rt Sx)
    (hSx : addScalarStack Sx + 3184 ≤ S) (Rc : RoAt S σ T pool wp tb cell sc (g.taken ++ g.ps.proofBlock) rw' m0 [(TranscriptTier.rcAddr, rcSize)]) (hrc : RcAt m0.dmem)
    (h : Carry rt S σ T pool wp tb cell sc g m0 h0 B P R L σ' lines pv sp bytes st.data) {cs : List E} (hcs : EsAt st.data.dmem (gf m0 2336) cs) (hcl : cs.length = 4) {e : Nat} (he : e < cs.length)
    (h14 : reg st.data .r14 = reg m0 .rdx) (hlen : (g.ps.proof ++ bytes).length < 2 ^ 61) {i ret : Nat} {S0 : SState} (hw : run productsCode Send.jt Send.cuts (Send.next i ret).i (Send.next i ret).S =
      some [⟨[], S0, .call addScalarSym ret⟩])
    (hS : S0.reg .rsp = some (.ptr 0 (0 : Nat)) ∧ S0.reg .rbp = some (.var 18) ∧ S0.reg .r13 = some (.var 19) ∧ S0.reg .rbx = some (.var 20) ∧ S0.reg .r14 = some (.var 21) ∧ S0.reg .rdi = some (.var 21) ∧
      S0.reg .rsi = some (.ptr 0 ((2336 + 24 * e + 8 : Nat) : Int)) ∧ writesWithin S0 [(0, 0, 8)] = true) (hpc : st.pc = Host.addrOf (k + i)) (hs : Reaches s0 st)
    (cont : ∀ st' σ'' pv', st'.pc = Host.addrOf (k + ret) → Carry rt S σ T pool wp tb cell sc g m0 h0 B P R L σ'' lines pv' (observed sp cs[e]) (bytes ++ cs[e].toBytes) st'.data → EsAt st'.data.dmem (gf m0 2336) cs →
      reg st'.data .r14 = reg m0 .rdx → Reaches s0 st' → Eventually (step1 Host.exe) (fun st ↦ Q st ∨ ProductsRefused k s0 st) st') : Eventually (step1 Host.exe) (fun st ↦ Q st ∨ ProductsRefused k s0 st) st := by
  have hdp := H.depth
  have hg0 : gf m0 0 = rspOf m0 - BitVec.ofNat 64 (depth m0) := H.gf0
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hS
  have hrs : (Send.next i ret).regions (ghosts m0 [reg st.data .rbp, reg st.data .r13, reg st.data .rbx, reg m0 .rdx]) = frameReg m0 :: [] := rfl
  refine tmpl_walk H h.kept hp hw hrs (fun _ hr ↦ by cases hr) .nil hpc (fun p hp' ↦ ?_) (fun w hw' ↦ by cases hw') (fun _ hp' ↦ by cases hp') (fun _ hp' ↦ by cases hp') (fun _ hp' ↦ by cases hp') (fun _ hp' ↦ by cases hp')
    ⟨rfl, trivial⟩ hs ⟨fun st1 hl1 hs1 ↦ ?_, trivial⟩
  · simp only [Send.next, Send.cut, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with (rfl | rfl | rfl | rfl) | rfl
    · exact (h.kept.rsp.trans hg0.symm).trans (frame_ptr H hrs 0).symm
    · rfl
    · rfl
    · rfl
    · exact h14
  obtain ⟨hk1, hf1, hq1⟩ := tmpl_leaf H h.kept hrs (fun _ hr ↦ by cases hr) .nil hl1 g1 (f' := depth m0 + 8) (by omega) g8 (fun p hp' ↦ by rw [List.mem_singleton.mp hp']; exact .inl ⟨rfl, by decide⟩)
  have q1 : ∀ q, ¬ scratchRet m0 S q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ hq1 q hq fun p hp' hne ↦ absurd (by rw [List.mem_singleton.mp hp']) hne
  exact add_call H hps hadd hSx Rc hrc h hk1 hf1 (by decide) q1 hl1.2.2.1 (Ag.es hcs (by rw [hcl]; exact hf1.ag (by decide) (by decide))) hcl he (tmpl_reg hl1 g6) ((tmpl_reg hl1 g7).trans (frame_ptr H hrs _)) hlen (tmpl_reg hl1 g2)
    (tmpl_reg hl1 g3) (tmpl_reg hl1 g4) (tmpl_reg hl1 g5) hs1 fun st' σ'' pv' p' ↦ cont st' σ'' pv' (p'.trans hl1.2.2.2)

/-- The words of the coefficients that are sent: that of the first is the sum of all. -/
def outS (e l : Nat) : Sym := if e = 0 then .bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.var (33 + l)) (.var (30 + l))) (.var (36 + l))) (.var (39 + l)) else .var (30 + (3 * e + l))

/-- The ghosts at 5370: the `ProverState`, and the batched coefficients. -/
def batchGhosts (m : MachineData) (ps : BitVec 64) (M : Msg) : List (BitVec 64) :=
  [reg m .rbp, reg m .r13, reg m .rbx, ps, 0, 0, 0, 0, 0, 0, 0, 0] ++ (List.range 12).map fun i ↦ lwk (i % 3) (M ⟨i / 3 % 4, Nat.mod_lt _ (by decide)⟩)

omit [Host] in
theorem batch_var {ps : BitVec 64} {M : Msg} (c : Fin 4) {l : Nat} (hl : l < 3) : ghosts m0 (batchGhosts m ps M) (30 + (3 * c.val + l)) = lwk l (M c) := by
  have hc := c.isLt
  unfold ghosts batchGhosts
  rw [ite_eq_right (by omega), List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
  simp only [List.length_cons, List.length_nil, List.getElem?_map]
  rw [show 30 + (3 * c.val + l) - 18 - (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 3 * c.val + l by omega, List.getElem?_range (by omega)]
  have e1 : (3 * c.val + l) % 3 = l := by omega
  have e2 : (3 * c.val + l) / 3 % 4 = c.val := by omega
  simp only [Option.map_some, Option.getD_some, e1, e2]

omit [Host] in
/-- Four scalars sent one after the other. -/
theorem four_sent (sp : Sponge) : ∀ (cs : List E) (h : cs.length = 4), observed (observed (observed (observed sp cs[0]) cs[1]) cs[2]) cs[3] = cs.foldl observed sp ∧
    bytes ++ cs[0].toBytes ++ cs[1].toBytes ++ cs[2].toBytes ++ cs[3].toBytes = bytes ++ cs.flatMap E.toBytes
  | [_, _, _, _], _ => ⟨rfl, by simp⟩

/-- **The four coefficients are sent**: from 5370 to the return of the last `add_scalar` (5400). -/
theorem coeffs_run (H : Home rt S σ T pool wp tb cell sc (g.taken ++ g.ps.proofBlock) rw' (g.regions m0) m0) (hps : PsIn rw' (reg m0 .rdx) g.ps) (hp : Placed productsCode k) (hadd : AddScalarAbort rt Sx)
    (hSx : addScalarStack Sx + 3184 ≤ S) (Rc : RoAt S σ T pool wp tb cell sc (g.taken ++ g.ps.proofBlock) rw' m0 [(TranscriptTier.rcAddr, rcSize)]) (hrc : RcAt m0.dmem)
    (h : Carry rt S σ T pool wp tb cell sc g m0 h0 B P R L σ' lines pv sp bytes st.data) {f : GkrFold} {l : E} (hM : ∀ c : Fin 4, CoeffAt m0 (1472 + 24 * c.val) (batch (roundMessages f) l c) st.data)
    (hpsw : FW m0 st.data 64 (reg m0 .rdx).toNat) (hlen : (g.ps.proof ++ bytes).length < 2 ^ 60) (hpc : st.pc = Host.addrOf (k + 5370)) (hs : Reaches s0 st)
    (cont : ∀ st' σ'' pv', st'.pc = Host.addrOf (k + 5400) → Carry rt S σ T pool wp tb cell sc g m0 h0 B P R L σ'' lines pv' ((roundCoeffs l f).foldl observed sp) (bytes ++ (roundCoeffs l f).flatMap E.toBytes) st'.data →
      reg st'.data .r14 = reg m0 .rdx → Reaches s0 st' → Eventually (step1 Host.exe) (fun st ↦ Q st ∨ ProductsRefused k s0 st) st') : Eventually (step1 Host.exe) (fun st ↦ Q st ∨ ProductsRefused k s0 st) st := by
  have hdp := H.depth
  have hg0 : gf m0 0 = rspOf m0 - BitVec.ofNat 64 (depth m0) := H.gf0
  have hrs : Send.batched.regions (ghosts m0 (batchGhosts st.data (reg m0 .rdx) (batch (roundMessages f) l))) = frameReg m0 :: [] := rfl
  refine tmpl_walk H h.kept hp Send.wBatched hrs (fun _ hr ↦ by cases hr) .nil hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun _ hp' ↦ by cases hp') (fun _ hp' ↦ by cases hp') (fun _ hp' ↦ by cases hp') (fun p hp' ↦ ?_)
    ⟨rfl, trivial⟩ hs ⟨fun st1 hl1 hs1 ↦ ?_, trivial⟩
  · simp only [Send.batched, Send.cut, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl
    · exact (h.kept.rsp.trans hg0.symm).trans (frame_ptr H hrs 0).symm
    · rfl
    · rfl
    · rfl
  · rcases List.mem_cons.mp hw' with rfl | hw'
    · exact frame_in H hrs (ByteWord.of hpsw rfl)
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw'
      have hi := List.mem_range.mp hi
      have h1 := hM ⟨i / 3, by omega⟩ (i % 3) (Nat.mod_lt _ (by decide))
      have h2 := batch_var (m0 := m0) (m := st.data) (ps := reg m0 .rdx) (M := batch (roundMessages f) l) ⟨i / 3, by omega⟩ (l := i % 3) (Nat.mod_lt _ (by decide))
      have e1 : 1472 + 24 * (i / 3) + 8 * (i % 3) = 1472 + 8 * i := by omega
      have e2 : 3 * (i / 3) + i % 3 = i := by omega
      simp only [e1, e2] at h1 h2
      exact frame_in H hrs (ByteWord.of h1 (congrArg BitVec.toNat h2))
  · simp only [Send.batched, List.mem_cons, List.not_mem_nil, or_false] at hp'
    have h0' : (Send.batched.envAt k (ghosts m0 (batchGhosts st.data (reg m0 .rdx) (batch (roundMessages f) l))) st.data).regions[0]? = some (frameBase m0, 3080) := rfl
    rcases hp' with rfl | rfl | rfl | rfl <;> exact frame_bound H h0' (by decide) (by decide) (by decide)
  have g1 : Send.wBatched.S0.reg .rsp = some (.ptr 0 (0 : Nat)) := by decide +kernel
  have hw1 : writesWithin Send.wBatched.S0 [(0, 0, 8), (0, 2344, 2440)] = true := by decide +kernel
  obtain ⟨hk1, hf1, hq1⟩ := tmpl_leaf H h.kept hrs (fun _ hr ↦ by cases hr) .nil hl1 g1 (f' := depth m0 + 8) (by omega) hw1
    (fun p hp' ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'; rcases hp' with rfl | rfl <;> exact .inl ⟨rfl, by decide⟩)
  have q1 : ∀ q, ¬ scratchRet m0 S q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ hq1 q hq fun p hp' hne ↦ absurd (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'; rcases hp' with rfl | rfl <;> rfl) hne
  generalize hcs : roundCoeffs l f = cs at cont
  have hcl : cs.length = 4 := by rw [← hcs]; rfl
  have hword : ∀ e < 4, ∀ i < 3, hasWord Send.batched Send.wBatched.S0 0 (2336 + (24 * e + 8 * i) + 8) (outS e i) = true := by decide +kernel
  have hes : EsAt st1.data.dmem (gf m0 2336) cs := by
    refine esAt_of_words (by rw [hcl]; exact gf_wrap H (by decide)) fun e he i hi ↦ ?_
    rw [hcl] at he
    have := tmpl_word H hrs hl1 (hword e he i hi)
    rw [gf_add] at this
    refine (congrArg (fun v ↦ WordAt st1.data.dmem (gf m0 2336 + BitVec.ofNat 64 (24 * e + 8 * i)) 8 (BitVec.toNat v)) ?_).mp this
    have bv := fun (c : Fin 4) ↦ batch_var (m0 := m0) (m := st.data) (ps := reg m0 .rdx) (M := batch (roundMessages f) l) c hi
    rw [← hcs]
    match e, he with
    | 0, _ =>
      show BinOp.apply .xor .W64 (BinOp.apply .xor .W64 (BinOp.apply .xor .W64 (ghosts m0 _ (33 + i)) (ghosts m0 _ (30 + i))) (ghosts m0 _ (36 + i))) (ghosts m0 _ (39 + i)) = lwk i _
      have b0 := bv 0
      have b1 := bv 1
      have b2 := bv 2
      have b3 := bv 3
      rw [show 30 + (3 * (0 : Fin 4).val + i) = 30 + i by show 30 + (3 * 0 + i) = _; omega] at b0
      rw [show 30 + (3 * (1 : Fin 4).val + i) = 33 + i by show 30 + (3 * 1 + i) = _; omega] at b1
      rw [show 30 + (3 * (2 : Fin 4).val + i) = 36 + i by show 30 + (3 * 2 + i) = _; omega] at b2
      rw [show 30 + (3 * (3 : Fin 4).val + i) = 39 + i by show 30 + (3 * 3 + i) = _; omega] at b3
      simp only [ProverAsm.Bus.X64.ProductsInto.Kernel.xor64, b0, b1, b2, b3]
      show _ = lwk i (batch (roundMessages f) l 0 + batch (roundMessages f) l 1 + batch (roundMessages f) l 2 + batch (roundMessages f) l 3)
      rw [lwk_add hi, lwk_add hi, lwk_add hi, BitVec.xor_comm (lwk i (batch (roundMessages f) l 1))]
    | 1, _ => exact bv 1
    | 2, _ => exact bv 2
    | 3, _ => exact bv 3
  have hl24 : ∀ v : E, v.toBytes.length = 24 := fun v ↦ by have := ProverAsm.Bus.X64.LayoutTables.esBytes_length [v]; simpa using this
  rw [List.length_append] at hlen
  refine add_call H hps hadd hSx Rc hrc h hk1 hf1 (by decide) q1 hl1.2.2.1 hes hcl (e := 0) (by omega) (tmpl_reg hl1 (show Send.wBatched.S0.reg .rdi = some (.var 21) by decide +kernel))
    ((tmpl_reg hl1 (show Send.wBatched.S0.reg .rsi = some (.ptr 0 ((2336 + 24 * 0 + 8 : Nat) : Int)) by decide +kernel)).trans (frame_ptr H hrs _)) (by rw [List.length_append]; omega)
    (tmpl_reg hl1 (show Send.wBatched.S0.reg .rbp = some (.var 18) by decide +kernel)) (tmpl_reg hl1 (show Send.wBatched.S0.reg .r13 = some (.var 19) by decide +kernel))
    (tmpl_reg hl1 (show Send.wBatched.S0.reg .rbx = some (.var 20) by decide +kernel)) (tmpl_reg hl1 (show Send.wBatched.S0.reg .r14 = some (.var 21) by decide +kernel)) hs1 fun st2 σ2 pv2 p2 c2 e2 r2 s2 ↦ ?_
  refine next_call H hps hp hadd hSx Rc hrc c2 e2 hcl (e := 1) (by omega) r2 (by simp only [List.length_append, hl24]; omega) Send.wNext1
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩ (p2.trans hl1.2.2.2) s2 fun st3 σ3 pv3 p3 c3 e3 r3 s3 ↦ ?_
  refine next_call H hps hp hadd hSx Rc hrc c3 e3 hcl (e := 2) (by omega) r3 (by simp only [List.length_append, hl24]; omega) Send.wNext2
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩ p3 s3 fun st4 σ4 pv4 p4 c4 e4 r4 s4 ↦ ?_
  refine next_call H hps hp hadd hSx Rc hrc c4 e4 hcl (e := 3) (by omega) r4 (by simp only [List.length_append, hl24]; omega) Send.wNext3
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩ p4 s4 fun st5 σ5 pv5 p5 c5 _ r5 s5 ↦ ?_
  have h4 := four_sent (bytes := bytes) sp cs hcl
  simp only [List.append_assoc] at c5 h4
  rw [h4.1, h4.2] at c5
  exact cont st5 σ5 pv5 p5 c5 r5 s5

/-! ## The challenge -/

/-- **The challenge is drawn**: from 5400 to 5414, with the challenge at 2256. No other challenge waits, so the code always calls `duplex`. -/
theorem draw_run (H : Home rt S σ T pool wp tb cell sc (g.taken ++ g.ps.proofBlock) rw' (g.regions m0) m0) (hps : PsIn rw' (reg m0 .rdx) g.ps) (hp : Placed productsCode k) (hD : DuplexSpec)
    (hSd : duplexStack + 3184 ≤ S) (Rc : RoAt S σ T pool wp tb cell sc (g.taken ++ g.ps.proofBlock) rw' m0 [(TranscriptTier.rcAddr, rcSize)]) (hrc : RcAt m0.dmem)
    (h : Carry rt S σ T pool wp tb cell sc g m0 h0 B P R L σ' lines pv sp bytes st.data) (h14 : reg st.data .r14 = reg m0 .rdx) (hpc : st.pc = Host.addrOf (k + 5400)) (hs : Reaches s0 st)
    (cont : ∀ st', st'.pc = Host.addrOf (k + 5414) → Carry rt S σ T pool wp tb cell sc g m0 h0 B P R L σ' lines pv (sampled sp).2 bytes st'.data → EsAt st'.data.dmem (gf m0 2256) [(sampled sp).1] →
      Reaches s0 st' → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have hdp := H.depth
  have hg0 : gf m0 0 = rspOf m0 - BitVec.ofNat 64 (depth m0) := H.gf0
  have tag := ProverAsm.Transcript.X64Tier.FsAt.tag_zero h.tr.2.1 h.tr.1
  have hpsin : ∀ q, InRange (reg m0 .rdx) 8 q → InRegions rw' q := fun q hq ↦ ⟨_, hps.state, Nat.lt_of_lt_of_le hq (show 8 ≤ psSize by decide)⟩
  have hseen1 : Seen S m0 st.data.dmem (reg m0 .rdx, 8) := by
    have := (rw_seen H h.kept hps.state (Nat.succ_pos _)).part (o := 0) (k := 8) (show 0 + 8 ≤ psSize by decide) (by decide)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have hrs : Send.drawn.regions (ghosts m0 [reg st.data .rbp, reg st.data .r13, reg st.data .rbx, reg m0 .rdx]) = frameReg m0 :: [(reg m0 .rdx, 8)] := rfl
  have hseen : ∀ r ∈ [(reg m0 .rdx, 8)], Seen S m0 st.data.dmem r := fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact hseen1
  have hpw : [(reg m0 .rdx, 8)].Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := List.pairwise_singleton _ _
  refine tmpl_walk H h.kept hp Send.wDrawn hrs hseen hpw hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun _ hp' ↦ by cases hp') (fun _ hp' ↦ by cases hp') (fun _ hp' ↦ by cases hp') (fun _ hp' ↦ by cases hp')
    ⟨rfl, trivial⟩ hs ⟨fun st1 hl1 hs1 ↦ ?_, trivial⟩
  · simp only [Send.drawn, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl
    · exact (h.kept.rsp.trans hg0.symm).trans (frame_ptr H hrs 0).symm
    · rfl
    · rfl
    · rfl
    · show reg st.data .r14 = (Send.drawn.envAt k _ st.data).base 1 + BitVec.ofInt 64 0
      rw [base_at (i := 0) hrs rfl, h14, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
  · obtain rfl := List.mem_singleton.mp hw'
    rw [base_at (i := 0) hrs rfl]
    intro i hi
    have hz : ∀ i < 8, Sym.byteOf (BitVec.ofNat 64 0) i = 0 := by decide
    show st.data.dmem.get? (reg m0 .rdx + BitVec.ofNat 64 0 + BitVec.ofNat 64 i) = some (Sym.byteOf (BitVec.ofNat 64 0) i)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, tag i hi, show 0#64 = BitVec.ofNat 64 0 from rfl, hz i hi]
  have g1 : Send.wDrawn.S0.reg .rsp = some (.ptr 0 (0 : Nat)) := by decide +kernel
  have hw1 : writesWithin Send.wDrawn.S0 [(0, 0, 8), (1, 0, 8)] = true := by decide +kernel
  obtain ⟨hk1, hf1, hq1⟩ := tmpl_leaf H h.kept hrs hseen hpw hl1 g1 (f' := depth m0 + 8) (by omega) hw1 (fun p hp' ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact .inl ⟨rfl, by decide⟩
    · refine .inr ⟨by decide, fun b' n' hb' ↦ ?_⟩
      rw [hrs] at hb'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
      exact ⟨le_rfl, fun q hq ↦ .inl (hpsin q hq)⟩)
  -- The tag is written as it was.
  have hwt : hasWord Send.drawn Send.wDrawn.S0 1 0 (.lit 0) = true := by decide +kernel
  have q1 : ∀ q, ¬ scratchRet m0 S q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ by
    by_cases hx : InRange (reg m0 .rdx) 8 q
    · have h1 := leaf_word hl1.1 hwt (show (Send.drawn.regions _)[1]? = some (reg m0 .rdx, 8) from rfl)
      have h2 := h1.byte (i := (q - reg m0 .rdx).toNat) hx
      have h3 := tag _ hx
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, eq_add_off] at h2
      rw [eq_add_off] at h3
      rw [h2, h3]
      rw [show (Sym.lit 0).eval _ = 0#64 from rfl, show (0#64).toNat = 0 from rfl, Nat.zero_div]
      rfl
    · refine hq1 q hq fun p hp' hne b' n' hb' hy ↦ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl
      · exact hne rfl
      · rw [hrs] at hb'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
        exact hx ((inRange_iff hseen1.noWrap).mpr (by simp only at hy; omega))
  have a := h.quiet H hps q1
  refine duplex_step H hD hSd Rc hrc hps hk1 hl1.2.2.1 (o := 2256) ((tmpl_reg hl1 (show Send.wDrawn.S0.reg .rdi = some (.ptr 0 ((2256 + 8 : Nat) : Int)) by decide +kernel)).trans (frame_ptr H hrs _)) (by decide)
    ((tmpl_reg hl1 (show Send.wDrawn.S0.reg .rsi = some (.ptr 1 0) by decide +kernel)).trans ?_) a.2 hs1 fun st2 hk2 ha hb hT ↦ ?_
  · show (Send.drawn.envAt k _ st.data).base 1 + BitVec.ofInt 64 0 = _
    rw [base_at (i := 0) hrs rfl, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
  · have e := ProverAsm.Transcript.X64Tier.sampled_none h.tr.1
    rw [show sampled sp = _ from e] at cont
    refine cont st2 (ha.pc.trans hl1.2.2.2) ⟨hk2, ((ha.regs .rbp rfl).trans (tmpl_reg hl1 (show Send.wDrawn.S0.reg .rbp = some (.var 18) by decide +kernel))).trans h.rbp,
      ((ha.regs .r13 rfl).trans (tmpl_reg hl1 (show Send.wDrawn.S0.reg .r13 = some (.var 19) by decide +kernel))).trans h.r13,
      ((ha.regs .rbx rfl).trans (tmpl_reg hl1 (show Send.wDrawn.S0.reg .rbx = some (.var 20) by decide +kernel))).trans h.rbx, FrSame.send h.frame (hf1.trans ha.frame) (by decide),
      (h.own.trans (a.1.sub rest_sub)).trans (ha.blocks.sub rest_sub), hT⟩ ⟨gf_wrap H (show 2256 + 24 * 1 ≤ 3072 by decide), by simpa using hb⟩ ha.reach

end

public section

variable [Host] {rt : Runtime} {k S Sx : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 : MachineData} {rw' : List (BitVec 64 × Nat)} {j r : Nat}

/-- **The message is sent and the challenge is drawn** (`RoundParts.send`). -/
theorem send (H : Home rt S σ T pool wp tb cell sc (g.taken ++ g.ps.proofBlock) rw' (g.regions m0) m0) (hr : ∀ b ∈ (reg m0 .rdx, TranscriptTier.psSize) :: psRest g, b ∈ rw') (hp : Placed productsCode k)
    (hadd : AddScalarAbort rt Sx) (hSx : addScalarStack Sx + 3184 ≤ S) (hDu : DuplexSpec) (hSd : duplexStack + 3184 ≤ S)
    (Rc : RoAt S σ T pool wp tb cell sc (g.taken ++ g.ps.proofBlock) rw' m0 [(TranscriptTier.rcAddr, rcSize)]) (hrc : RcAt m0.dmem)
    (Rt : RoAt S σ T pool wp tb cell sc (g.taken ++ g.ps.proofBlock) rw' m0 (tableRegions [(".LCPI384_6", reduceNibbles)])) (hT : TablesAt m0 S [(".LCPI384_6", reduceNibbles)])
    (hP : ∀ t, (g.P t).size = 2 ^ g.D) (hD : g.D ≤ 60) (hpf : g.ps.proof.length < 2 ^ 32) :
    Part k 5159 (Frame.Round rt S σ T pool wp tb cell sc g m0 j r)
      fun st ↦ if r + 1 = g.D - leftAt g.D j then At k 5485 (LastAt rt S σ T pool wp tb cell sc g m0 j r 0) st else At k 5433 (PushedAt rt S σ T pool wp tb cell sc g m0 j r) st := by
  rintro m ⟨x, sp, bytes, σ1, lines, B, P, R, L, ls, h⟩
  have hdp := H.depth
  have hg0 : gf m0 0 = rspOf m0 - BitVec.ofNat 64 (depth m0) := H.gf0
  have hps : PsIn rw' (reg m0 .rdx) g.ps := ⟨hr _ List.mem_cons_self, fun b hb ↦ hr b (List.mem_cons_of_mem _ hb)⟩
  have h1 := h.step
  have hW := h1.walking
  have hlt := h.lt
  have h2 : stepHeight (leftAt g.D j) = 2 := by unfold stepHeight; rw [ite_eq_right (by have := h1.two.2; omega)]
  have hby := bytes_bound hP hD h2 (by have := h1.two.1; omega) h1.state
  have hrl : r < x.s.point.length := by rw [h1.point.1]; exact hlt
  have hst := round_state h2 h1.state hrl
  have hrest := (rest_of_run h1.state hrl.le).2
  have hc0 : Carry rt S σ T pool wp tb cell sc g m0 m B P R L σ1 lines B.proof sp bytes m :=
    ⟨(kept_body H).mp hW.kept, rfl, rfl, rfl, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, hW.transcript⟩
  have hlen : (g.ps.proof ++ bytes).length < 2 ^ 60 := by rw [List.length_append]; omega
  refine batch_run H hps hp Rt hT (st := ⟨m, _⟩) hc0 h.messages h.combiner rfl (.refl _) fun st2 p2 c2 M2 s2 ↦ ?_
  refine coeffs_run H hps hp hadd hSx Rc hrc c2 M2 (c2.frame.word (by decide) (by decide) hW.fixed.ps) hlen p2 s2 fun st3 σ3 pv p3 c3 r3 s3 ↦ ?_
  refine draw_run H hps hp hDu hSd Rc hrc c3 r3 p3 s3 fun st4 p4 c4 e4 s4 ↦ ?_
  simp only at hst
  generalize hsp : sampled ((roundCoeffs x.c x.fold).foldl observed sp) = q at hst c4 e4
  obtain ⟨c, sp'⟩ := q
  generalize hbs : bytes ++ (roundCoeffs x.c x.fold).flatMap E.toBytes = bytes' at hst c4
  simp only at hst c4 e4
  -- The challenge is appended.
  have hk4 := c4.kept
  have hRm := h1.rs.2.1
  have hcap : r < R.cap := by have := h1.rs.2.2.2; omega
  have hsm := hRm.small
  have hRb : R.block 24 = [(R.ptr, 24 * R.cap)] := by rw [Buf.block, ite_eq_right (by omega)]
  have inR : (R.ptr, 24 * R.cap) ∈ frontB g B ++ pv.block 1 ++ backB P R L := List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (by rw [hRb]; exact List.mem_singleton_self _)))
  have hslot : Seen S m0 st4.data.dmem (off R.ptr (24 * r), 24) := (own_seen H hk4 inR).part (by simp only; omega) (by decide)
  have inS : ∀ q, InRange (off R.ptr (24 * r)) 24 q → InRange R.ptr (24 * R.cap) q := fun q hq ↦ by
    have h1 : (q - off R.ptr (24 * r)).toNat < 24 := hq
    have e : q = R.ptr + BitVec.ofNat 64 (24 * r + (q - off R.ptr (24 * r)).toNat) := by rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact eq_add_off.symm
    rw [e]; exact inRange_lt' (by omega)
  have ew : ∀ i < 3, FW m0 st4.data (2256 + 8 * i) (lwk i c).toNat := fun i hi ↦ by
    have := esAt_words e4 (e := 0) (m := i) Nat.one_pos hi
    rw [Nat.mul_zero, Nat.zero_add, ← gf_add] at this
    exact this
  have wlen : FW m0 st4.data 2200 r := c4.frame.word (by decide) (by decide) (by
    have := ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt hRm.len
    rwa [show off (gf m0 2184) 16 = gf m0 2200 from (gf_add m0 2184 16).symm] at this)
  have wcap : FW m0 st4.data 2184 R.cap := c4.frame.word (by decide) (by decide) (ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt hRm.cap)
  have wptr : FW m0 st4.data 2192 R.ptr.toNat := c4.frame.word (by decide) (by decide) (by
    have := ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt hRm.ptr
    rwa [show off (gf m0 2184) 8 = gf m0 2192 from (gf_add m0 2184 8).symm] at this)
  have wrnd : FW m0 st4.data 2288 (g.D - leftAt g.D j) := c4.frame.word (by decide) (by decide) h.rounds.1
  let G : List (BitVec 64) := [reg st4.data .rbp, reg st4.data .r13, BitVec.ofNat 64 r, lwk 0 c, lwk 1 c, lwk 2 c, BitVec.ofNat 64 r, BitVec.ofNat 64 R.cap, R.ptr, off R.ptr (24 * r), BitVec.ofNat 64 (g.D - leftAt g.D j)]
  have hrs : Send.store.regions (ghosts m0 G) = frameReg m0 :: [(off R.ptr (24 * r), 24)] := rfl
  have hseen : ∀ r' ∈ [(off R.ptr (24 * r), 24)], Seen S m0 st4.data.dmem r' := fun r' hr' ↦ by rw [List.mem_singleton.mp hr']; exact hslot
  have hpw : [(off R.ptr (24 * r), 24)].Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := List.pairwise_singleton _ _
  -- What both exits have.
  have fin : ∀ (S0 : SState) (c0 : List (SBool × Bool)) (stp : Stop) (st5 : MachineState), S0.reg .rsp = some (.ptr 0 (8 : Nat)) → S0.reg .rbp = some (.var 18) →
      writesWithin S0 [(0, 2208, 2216), (0, 2872, 2880), (1, 0, 24)] = true →
      (hasWord Send.store S0 0 (2200 + 8) (.bin .add .W64 (.var 24) (.lit 1)) = true ∧ hasWord Send.store S0 0 (2864 + 8) (.bin .add .W64 (.var 20) (.lit 1)) = true ∧
        ∀ i < 3, hasWord Send.store S0 1 (8 * i) (.var (21 + i)) = true) →
      (Leaf.mk c0 S0 stp).Holds (Send.store.envAt k (ghosts m0 G) st4.data) k st5 →
      InRound rt S σ T pool wp tb cell sc g m0 j r 0 x ⟨x.s, x.c, x.rs ++ [c], gkrFold 2 x.fold c⟩ c sp' bytes' [] σ3 lines { B with proof := pv } P R L ls st5.data := by
    intro S0 c0 stp st5 g1 g2 g3 ⟨g4, g5, g6⟩ hl5
    obtain ⟨hk5, hf5, hq5⟩ := tmpl_leaf H hk4 hrs hseen hpw hl5 g1 (f' := depth m0) (by omega) g3 (fun p hp' ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl
      · exact .inl ⟨rfl, by decide⟩
      · exact .inl ⟨rfl, by decide⟩
      · refine .inr ⟨by decide, fun b' n' hb' ↦ ?_⟩
        rw [hrs] at hb'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
        exact ⟨le_rfl, fun q hq ↦ .inr ⟨_, inR, inS q hq⟩⟩)
    have q5 : ∀ q, ¬ scratchRet m0 S q → ¬ InRange (off R.ptr (24 * r)) 24 q → st5.data.dmem.get? q = st4.data.dmem.get? q := fun q hq hx ↦ hq5 q hq fun p hp' hne b' n' hb' hy ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl
      · exact hne rfl
      · exact hne rfl
      · rw [hrs] at hb'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
        exact hx ((inRange_iff hslot.noWrap).mpr (by simp only at hy; omega))
    have hoth : ∀ b ∈ frontB g B ++ pv.block 1 ++ backB P R L, b ≠ (R.ptr, 24 * R.cap) → ∀ q, InRange b.1 b.2 q → st5.data.dmem.get? q = st4.data.dmem.get? q := fun b hb hn q hq ↦
      q5 q (hk4.own_stk H hb hq) fun hx ↦ hn (own_eq hk4 hb inR hq (inS q hx))
    have hnd := own_nodup hk4
    -- The blocks besides the challenges'.
    have hoo : OwnSame (frontB g B ++ (P.block 24 ++ (List.finRange 3).flatMap fun t ↦ (L t).blocks)) m.dmem st5.data.dmem := fun b hb q hq ↦ by
      have hb1 : b ∈ frontB g B ++ backB P R L := (List.mem_append.mp hb).elim (List.mem_append_left _) fun hb ↦ List.mem_append_right _
        ((List.mem_append.mp hb).elim (fun hb ↦ List.mem_append_left _ (List.mem_append_left _ hb)) (List.mem_append_right _))
      refine (hoth b (rest_sub b hb1) (fun hx ↦ ?_) q hq).trans (c4.own b hb1 q hq)
      subst hx
      have e1 : (frontB g B ++ pv.block 1 ++ backB P R L).count (R.ptr, 24 * R.cap) ≤ 1 := List.nodup_iff_count_le_one.mp hnd _
      have e2 := List.count_pos_iff.mpr hb
      simp only [backB, hRb, List.count_append, List.count_singleton_self] at e1 e2
      omega
    have hff : FrSame m0 (sendL ++ frOf [(0, 2208, 2216), (0, 2872, 2880), (1, 0, 24)]) m.dmem st5.data.dmem := c4.frame.trans hf5
    have hT5 : TranscriptIn σ3 st5.data.dmem (reg m0 .rdx) g.ps sp' bytes' pv := by
      refine TranscriptIn.keep c4.tr (fun q ⟨b, hb, hin⟩ ↦ ?_) fun b hb ↦ ProverAsm.Transcript.X64Tier.ProverStateAt.live c4.tr.2 b hb
      rcases ps_blocks hps hb with hb | hb
      · exact q5 q (fun hx ↦ H.stk_blocks hx (inl_reg ⟨b, hb, hin⟩)) fun hx ↦ hk4.own_rw H inR (inS q hx) ⟨b, hb, hin⟩
      · refine hoth b (List.mem_append_left _ (List.mem_append_right _ hb)) (fun hx ↦ ?_) q hin
        subst hx
        have e1 : (frontB g B ++ pv.block 1 ++ backB P R L).count (R.ptr, 24 * R.cap) ≤ 1 := List.nodup_iff_count_le_one.mp hnd _
        have e2 := List.count_pos_iff.mpr hb
        simp only [backB, hRb, List.count_append, List.count_singleton_self] at e1
        omega
    have runs : ∀ b ∈ B.runBlocks g, b ∈ frontB g B ++ (P.block 24 ++ (List.finRange 3).flatMap fun t ↦ (L t).blocks) := fun _ hb ↦ List.mem_append_left _ (List.mem_append_left _ hb)
    have fx := hW.fixed.keep hff (by decide) hoo runs
    have en := hW.ends.keep hff (by decide)
    have ag : ∀ {o n : Nat}, clear (sendL ++ frOf [(0, 2208, 2216), (0, 2872, 2880), (1, 0, 24)]) o n = true → o + n ≤ 3072 → Ag m.dmem st5.data.dmem (gf m0 o) n := fun h1 h2 ↦ hff.ag h1 h2
    have one : ∀ v, v < 2 ^ 63 → BinOp.apply .add .W64 (BitVec.ofNat 64 v) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (v + 1) := fun v _ ↦ by rw [Lin.add_apply, ← BitVec.ofNat_add]
    have nat : ∀ v, v < 2 ^ 63 → (BitVec.ofNat 64 v).toNat = v := fun v hv ↦ by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have u2200 : FW m0 st5.data 2200 (r + 1) := by
      have := tmpl_word H hrs hl5 g4
      rwa [show (Sym.bin .add .W64 (.var 24) (.lit 1)).eval (Send.store.envAt k (ghosts m0 G) st4.data) = BitVec.ofNat 64 (r + 1) from one r (by omega), nat _ (by omega)] at this
    have u2864 : FW m0 st5.data 2864 (r + 1) := by
      have := tmpl_word H hrs hl5 g5
      rwa [show (Sym.bin .add .W64 (.var 20) (.lit 1)).eval (Send.store.envAt k (ghosts m0 G) st4.data) = BitVec.ofNat 64 (r + 1) from one r (by omega), nat _ (by omega)] at this
    have hnew : EsAt st5.data.dmem (off R.ptr (24 * r)) [c] := by
      refine esAt_of_words hslot.noWrap fun e he i hi ↦ ?_
      obtain rfl : e = 0 := Nat.lt_one_iff.mp he
      have := leaf_word hl5.1 (g6 i hi) (show (Send.store.regions (ghosts m0 G))[1]? = some (off R.ptr (24 * r), 24) from rfl)
      rw [Nat.mul_zero, Nat.zero_add]
      refine (congrArg (fun v ↦ WordAt st5.data.dmem (off R.ptr (24 * r) + BitVec.ofNat 64 (8 * i)) 8 (BitVec.toNat v)) ?_).mp this
      interval_cases i <;> rfl
    have hold : EsAt st5.data.dmem R.ptr x.rs := by
      have hw := (own_live hk4 inR).2.1
      unfold NoWrap at hw
      refine Ag.es h1.rs.2.2.1 fun i hi ↦ ?_
      rw [h1.rs.1] at hi
      have hq := inRange_lt' (a := R.ptr) (n := 24 * R.cap) (i := i) (by omega)
      refine (q5 _ (hk4.own_stk H inR hq) fun hx ↦ ?_).trans (c4.own _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (by rw [hRb]; exact List.mem_singleton_self _)))) _ hq)
      simp only at hw
      have a1 : (off R.ptr (24 * r)).toNat = R.ptr.toNat + 24 * r := toNat_add_ofNat _ _ (by omega)
      rw [inRange_iff hslot.noWrap, a1, toNat_add_ofNat _ _ (by omega)] at hx
      omega
    exact {
      state := hst
      next := rfl
      rest := hrest
      two := h1.two
      lt := hlt
      walking := ⟨by rw [List.append_nil]; exact (kept_body H).mpr hk5, ((tmpl_reg hl5 g2).trans c4.rbp).trans hW.rbp, ⟨fx.ps, fx.inTask, fx.depth, fx.result, fx.runLen, fx.runPtr, fx.runs⟩,
        ⟨en.runBytes, en.runEnd, en.sponge, en.proof, en.rounds, en.error1, en.error2⟩, fun u ↦ by
          have := (hW.trees u).keep (ag (o := 2624 + 24 * u.val) (n := 24) (by revert u; decide) (by have := u.isLt; omega)) hoo fun _ hx ↦ List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, List.mem_finRange u, hx⟩))
          exact ⟨this.outer, this.levels⟩, hT5⟩
      left := Ag.word h1.left (ag (by decide) (by decide))
      rounds := ⟨Ag.word h.rounds.1 (ag (by decide) (by decide)), Ag.word h.rounds.2 (ag (by decide) (by decide))⟩
      round := u2864
      combiner := Ag.es h.combiner (ag (o := 2816) (n := 24) (by decide) (by decide))
      challenge := Ag.es e4 (hf5.ag (o := 2256) (n := 24) (by decide) (by decide))
      values := ⟨h1.values.1, Ag.es h1.values.2 (by rw [h1.values.1]; exact ag (by decide) (by decide))⟩
      point := ⟨h1.point.1, h1.point.2.1.keep (ag (by decide) (by decide)), Ag.es h1.point.2.2 (Buf.ag hoo (fun _ hx ↦ List.mem_append_right _ (List.mem_append_left _ hx)) h1.point.2.1.le)⟩
      rs := by
        refine ⟨h1.rs.1, ⟨Ag.usize hRm.cap (ag (by decide) (by decide)), ?_, ?_, by omega, hsm, hRm.ne, hRm.aligned⟩, ?_, h1.rs.2.2.2⟩
        · have := Ag.usize hRm.ptr (d' := st5.data.dmem) (by rw [show off (gf m0 2184) 8 = gf m0 2192 from (gf_add m0 2184 8).symm]; exact ag (by decide) (by decide))
          exact this
        · rw [show off (gf m0 2184) 16 = gf m0 2200 from (gf_add m0 2184 16).symm]
          exact ProverAsm.Bus.X64.usizeAt_of_wordAt u2200 (by omega)
        · refine ProverAsm.Bus.X64.FoldWindow.esAt_append hold (by rw [h1.rs.1]; exact hnew) ?_
          have hw := (own_live hk4 inR).2.1
          unfold NoWrap at hw ⊢
          rw [h1.rs.1]
          simp only [List.length_cons, List.length_nil] at hw ⊢
          omega
      trees := fun t ↦ by
        rw [ite_eq_right (Nat.not_lt_zero _), ite_eq_right (Nat.not_lt_zero _), Nat.sub_zero]
        refine (h1.trees t).keep (ag (o := 1808 + 104 * t.val) (n := 104) (by revert t; decide) (by have := t.isLt; omega)) hoo fun _ hx ↦ ?_
        exact List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, List.mem_finRange t, hx⟩)) }
  have he1 : BinOp.apply .add .W64 (BitVec.ofNat 64 r) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (r + 1) := by rw [Lin.add_apply, ← BitVec.ofNat_add]
  refine tmpl_walk H hk4 hp Send.wStore hrs hseen hpw p4 (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun _ hp' ↦ by cases hp') (fun p hp' ↦ ?_) (fun _ hp' ↦ by cases hp') (fun p hp' ↦ ?_) ⟨trivial, trivial, rfl, trivial⟩ s4
    ⟨fun st5 hl5 s5 ↦ ?_, fun st5 hl5 s5 ↦ ?_, fun st5 hl5 s5 ↦ ?_, trivial⟩
  · simp only [Send.store, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl
    · exact (hk4.rsp.trans hg0.symm).trans (frame_ptr H hrs 0).symm
    · rfl
    · rfl
    · exact c4.rbx.trans h.rbx
  · simp only [Send.store, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact frame_in H hrs (ByteWord.of (ew 0 (by decide)) rfl)
    · exact frame_in H hrs (ByteWord.of (ew 1 (by decide)) rfl)
    · exact frame_in H hrs (ByteWord.of (ew 2 (by decide)) rfl)
    · exact frame_in H hrs (ByteWord.ofNat wlen)
    · exact frame_in H hrs (ByteWord.ofNat wcap)
    · exact frame_in H hrs (ByteWord.of wptr rfl)
    · exact frame_in H hrs (ByteWord.ofNat wrnd)
  · rw [List.mem_singleton.mp hp']
    show BinOp.apply .add .W64 R.ptr (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 r) (BinOp.apply .mul .W64 (BitVec.ofNat 64 r) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) =
      (Send.store.envAt k _ st4.data).base 1 + BitVec.ofInt 64 0
    rw [base_at (i := 0) hrs rfl, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
    simp only [Lin.add_apply, Lin.mul_apply, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
    rw [show (r + r * 2) * 8 = 24 * r by omega]
  · rw [List.mem_singleton.mp hp']
    exact frame_bound H (show (Send.store.envAt k _ st4.data).regions[0]? = some (frameBase m0, 3080) from rfl) (by decide) (by decide) (by decide)
  · have hI := fin _ _ _ st5 (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ hl5
    have e1 : (!CmpOp.ult.apply .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 r) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 (g.D - leftAt g.D j))) = true := hl5.2.1.1
    rw [he1] at e1
    have e2 : CmpOp.ult.apply .W64 (BitVec.ofNat 64 (r + 1)) (BitVec.ofNat 64 (g.D - leftAt g.D j)) = false := by simpa using e1
    have := of_decide_eq_false (cmp_ult (by omega) (by omega) e2).symm
    have hlast : r + 1 = g.D - leftAt g.D j := by omega
    refine .done _ (.inl ?_)
    rw [ite_eq_left hlast]
    exact ⟨hl5.2.2, x, _, c, sp', bytes', σ3, lines, _, P, R, L, ls, hI, hlast, by decide, fun t ht ↦ absurd ht (Nat.not_lt_zero _),
      ((tmpl_reg hl5 (show Send.wStore.S0.reg .r13 = some (.var 19) by decide +kernel)).trans c4.r13).trans hW.r13, tmpl_reg hl5 (show Send.wStore.S0.reg .rbx = some (.lit 0) by decide +kernel)⟩
  · have hI := fin _ _ _ st5 (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ hl5
    have e1 : (!CmpOp.ult.apply .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 r) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 (g.D - leftAt g.D j))) = false := hl5.2.1.1
    rw [he1] at e1
    have e2 : CmpOp.ult.apply .W64 (BitVec.ofNat 64 (r + 1)) (BitVec.ofNat 64 (g.D - leftAt g.D j)) = true := by simpa using e1
    have hmore := of_decide_eq_true (cmp_ult (by omega) (by omega) e2).symm
    refine .done _ (.inl ?_)
    rw [ite_eq_right (by omega)]
    exact ⟨hl5.2.2, x, _, c, sp', bytes', σ3, lines, _, P, R, L, ls, hI, hmore,
      ((tmpl_reg hl5 (show Send.wStore.S1.reg .r13 = some (.var 19) by decide +kernel)).trans c4.r13).trans hW.r13, tmpl_reg hl5 (show Send.wStore.S1.reg .rbx = some (.var 20) by decide +kernel)⟩
  · -- There is room for the challenge.
    exfalso
    have e1 : (!CmpOp.eq.apply .W64 (BitVec.ofNat 64 r) (BitVec.ofNat 64 R.cap)) = false := hl5.2.1.1
    have e2 : CmpOp.eq.apply .W64 (BitVec.ofNat 64 r) (BitVec.ofNat 64 R.cap) = true := by simpa using e1
    have := of_decide_eq_true (cmp_eq (by omega) (by omega) e2).symm
    omega

end

end ProverAsm.Bus.X64.Products.Round

#guard_axioms ProverAsm.Bus.X64.Products.Round.send
