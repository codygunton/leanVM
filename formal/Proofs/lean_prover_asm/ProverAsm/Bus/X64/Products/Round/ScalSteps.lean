module

public import ProverAsm.Bus.X64.Products.Round.LastTree
public import ProverAsm.Bus.X64.Products.Round.ScalCuts
public import ProverAsm.Bus.X64.Products.Kit.PathOut
import ProverAsm.Bus.X64.Products.Round.ScalWalks
import ProverAsm.Bus.X64.Products.Kit.Kept
import ProverAsm.Bus.X64.Products.Kit.WalkRo
import ProverAsm.Runtime.Fragment
import ProverAsm.Bus.X64.Products.Kit.Stage
import ProverAsm.Bus.X64.Products.Keep
public import ProverAsm.Bus.X64.Products.Two.LoopFacts
import ProverAsm.Bus.X64.Products.Scalars
import ProverAsm.Bus.X64.Products.Two.ScalFacts
import ProverAsm.Bus.X64.FoldWindow.Inv
import ProverAsm.Bus.X64.Products.Slots.Tramp.FamsJob
import ProverAsm.Model.Gkr.Products.Fused
import ProverAsm.Model.Gkr.Products.Rows
import ProverAsm.Bus.X64.Products.Two.MsgEnv
import ProverAsm.Bus.X64.Products.Two.Pad
import all ProverAsm.Bus.X64.Products.Two.Pad
import ProverAsm.Bus.X64.Products.Two.Take
import all ProverAsm.Bus.X64.Products.Two.Take
import ProverAsm.Bus.X64.Products.Two.Runs
import all ProverAsm.Bus.X64.Products.Two.Runs
import ProverAsm.Bus.X64.Products.Two.Odd.Row
import all ProverAsm.Bus.X64.Products.Two.Odd.Row
import ProverAsm.Bus.X64.Products.Build.Start
import all ProverAsm.Bus.X64.Products.Build.Start
import ProverAsm.Bus.X64.Products.Begin.Copy
import all ProverAsm.Bus.X64.Products.Begin.Copy
import ProverAsm.Transcript.X64Tier.Common
import ProverAsm.Heavy

/-!
# The fold of a tree below 1024 rows: a buffer's free and a task's call

`free_at`: a buffer is freed if it has a block. `task_call`: `fold_and_message_scalar`'s task folds the rows of 16 pairs into the new block and leaves their message at 1472.
-/

namespace ProverAsm.Bus.X64.Products.Round.Scal

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Statement.Transcript ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame
open ProverAsm.Bus.X64.Products.Two (stay_in eq_dec in_frame ag_frame in_hold vec_of buf_in)
open ProverAsm.Bus.X64.Products.Two.Odd (con_seen conA el_word)
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Model.Gkr (Sorted LayerState)
open ProverX64V3Clmul.Bus.GkrProveProductsWith (jumpTargets)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

open ProverAsm.Bus.X64.Products.Round.Last (at0 tr)
open ProverAsm.Model.Gkr (Msg SplitEq coarsen sumTasks foldRowList Rep famsTask_toList)
open ProverAsm.Bus.X64.Products.Two (allOf_intro msgW Gathered msgW_add msg_words weights_in weights_keep sumTasks_succ)

set_option Elab.async false

@[expose] public section

/-- The places of the frame that a task reads. -/
def envF (t : Nat) : List (Nat × Nat) := [(1216, 64), (2448, 8), (2616, 8), (2128, 24), (tr t, 24), (1680, 24), (1344, 24), (1728, 80), (2936, 8)]

/-- **What a task reads**: the tree's values, the runs of the folded rows and of their pairs, the challenge, the weights, and the words of its environment. The folded rows go to `q`. -/
structure FamsIn (m0 : MachineData) (t : Nat) (W : EqBufs) (eq : SplitEq) (b : Buf) (values : Array E) (V1 : Buf) (id : List (Nat × Nat)) (V2 : Buf) (idp : List (Nat × Nat)) (c : E) (q : BitVec 64) (rows pairs : Nat) (hold : List (BitVec 64 × Nat)) (m : MachineData) : Prop where
  vec : VecAt m.dmem (gf m0 (tr t)) b.ptr values.size
  values : EsAt m.dmem b.ptr values.toList ∧ values.size ≤ b.cap ∧ ∀ x ∈ b.block 24, x ∈ hold
  id : V1.At m.dmem (gf m0 2128) id.length ∧ RangesAt m.dmem V1.ptr id ∧ ∀ x ∈ V1.block 16, x ∈ hold
  idp : V2.At m.dmem (gf m0 1344) idp.length ∧ RangesAt m.dmem V2.ptr idp ∧ ∀ x ∈ V2.block 16, x ∈ hold
  c : EsAt m.dmem (gf m0 1680) [c]
  weights : WeightsAt m.dmem (gf m0 1728) W eq ∧ ∀ x ∈ W.blocks, x ∈ hold
  env : ∀ j < 8, FW m0 m (1216 + 8 * j) (gf m0 ([2448, 2616, 2128, tr t, 1680, 1344, 1728, 2936].getD j 0)).toNat
  pairs : FW m0 m 2448 pairs
  rows : FW m0 m 2616 rows
  dst : FW m0 m 2936 q.toNat

/-- The folded rows below `n`. -/
def rowsTo (values : Array E) (c : E) (n : Nat) : List E := (List.range' 0 n).flatMap (foldRowList values c)

end

public section

theorem envF_ok : ∀ t < 3, ∀ r ∈ envF t, r.1 + r.2 ≤ 3072 ∧ ∀ l ∈ [(1472, 1568)], r.1 + r.2 ≤ l.1 ∨ l.2 ≤ r.1 := by decide

theorem rowsTo_length (values : Array E) (c : E) (n : Nat) : (rowsTo values c n).length = 4 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have : rowsTo values c (n + 1) = rowsTo values c n ++ foldRowList values c n := by unfold rowsTo; rw [List.range'_concat, List.flatMap_append]; simp
    rw [this, List.length_append, ih]
    rfl

theorem rowsTo_add (values : Array E) (c : E) (n k : Nat) : rowsTo values c (n + k) = rowsTo values c n ++ (List.range' n k).flatMap (foldRowList values c) := by
  unfold rowsTo
  rw [← List.flatMap_append, ← List.range'_append_1, Nat.zero_add]

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 h0 : MachineData} {k : Nat} {s0 st : MachineState}
  {lines : Nat → BitVec 64 × Nat} {R : MachineState → Prop} {l1 l2 hold : List (BitVec 64 × Nat)} {pv : VecHdr} {sp : Sponge} {bytes : List UInt8} {L : List (Nat × Nat)} {t : Nat}

local notation "Path'" => Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 Reg64.rdx) g.ps
local notation "Home'" => Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0

/-- **A buffer's free**, if it has a block. The registers `xs` and the words `fs` are of the cut, and the registers `ks` stay. -/
theorem free_at (H : Home') (hp : Placed productsCode k) (hfree : FreeSpec rt Sr) (hSr : Sr + 3184 ≤ S) (hop : ∀ b ∈ openBlocks g.ps.heap, b ∈ σ.live) {i ret o z : Nat} {xs ks : List (Reg64 × Sym)} {fs : List (Nat × Sym)} {a : BitVec 64}
    (hw : walkOk productsCode jumpTargets cuts (atFree i ret o xs fs) (wFree ret ks) = true ∧ stays [] (wFree ret ks) = true) (hks : ∀ p ∈ ks, calleeSaved p.1 = true) {b : Buf} (P : Path' L hold h0 lines (depth m0) l1 (b.block z ++ l2) σ' pv sp bytes st.data)
    (hh : ∀ x ∈ hold, x ∈ l1 ++ l2) (w0 : FW m0 st.data o b.cap) (w1 : FW m0 st.data (o + 8) b.ptr.toNat)
    (hx : ∀ p ∈ xs, reg st.data p.1 = p.2.eval ((atFree i ret o xs fs).envAt k (ghosts m0 [gotAddr "free", 0, BitVec.ofNat 64 b.cap, b.ptr, a]) st.data))
    (hf : ∀ x ∈ fs, FW m0 st.data x.1 (x.2.eval ((atFree i ret o xs fs).envAt k (ghosts m0 [gotAddr "free", 0, BitVec.ofNat 64 b.cap, b.ptr, a]) st.data)).toNat) (hpc : st.pc = Host.addrOf (k + i)) (hs : Reaches s0 st)
    (cont : ∀ st' σ'', st'.pc = Host.addrOf (k + ret) → Path' L hold h0 lines (depth m0) l1 l2 σ'' pv sp bytes st'.data → FrSame m0 [] st.data.dmem st'.data.dmem → OwnSame (l1 ++ pv.block 1 ++ l2) st.data.dmem st'.data.dmem →
      AllOf (fun p : Reg64 × Sym ↦ reg st'.data p.1 = p.2.eval ((atFree i ret o xs fs).envAt k (ghosts m0 [gotAddr "free", 0, BitVec.ofNat 64 b.cap, b.ptr, a]) st.data)) ks → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hsy : "free" ∈ runtimeSyms := by decide +kernel
  have hN : b.cap < 2 ^ 64 := w0.2 ▸ wordOf_lt_pow _ _ 8
  let vs : List (BitVec 64) := [gotAddr "free", 0, BitVec.ofNat 64 b.cap, b.ptr, a]
  have hrs : (atFree i ret o xs fs).regions (ghosts m0 vs) = frameReg m0 :: [(gotAddr "free", 8)] := rfl
  have bg : ((atFree i ret o xs fs).envAt k (ghosts m0 vs) st.data).base 1 = gotAddr "free" := base_at (i := 0) hrs rfl
  have c0 : ∀ {u : Bool}, (SBool.cmp .eq .W64 (.var 20) (.lit 0)).eval ((atFree i ret o xs fs).envAt k (ghosts m0 vs) st.data) = u → u = decide (b.cap = 0) := fun {u} h ↦ by
    have h1 : CmpOp.eq.apply .W64 (BitVec.ofNat 64 b.cap) (BitVec.ofNat 64 0) = u := h
    rw [← h1, eq_dec]
    congr 1
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN]
    rfl
  have keep : ∀ x ∈ l1 ++ pv.block 1 ++ l2, x ∈ l1 ++ pv.block 1 ++ (b.block z ++ l2) := fun x hx ↦ (List.mem_append.mp hx).elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ (List.mem_append_right _ h)
  have less : ∀ {st' : MachineState} {l : List (Reg64 × Sym)}, AllOf (fun p : Reg64 × Sym ↦ reg st'.data p.1 = p.2.eval ((atFree i ret o xs fs).envAt k (ghosts m0 vs) st.data)) (ks ++ l) →
      ∀ p ∈ ks, reg st'.data p.1 = p.2.eval ((atFree i ret o xs fs).envAt k (ghosts m0 vs) st.data) := fun h p hp' ↦ mem_of_allOf h (List.mem_append_left _ hp')
  refine P.want H (psIn g m0) hp (c := (0, 0)) hw.1 (stay_in hw.2 rfl) hrs (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact got_seen H P.kept hsy) (List.pairwise_singleton _ _) hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_)
    (fun p hp' ↦ by rw [List.mem_singleton.mp hp']; exact bg) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (.inl rfl) (fun w hw' p hp' ↦ ?_) hs ⟨fun st1 G hs1 hlv ↦ ?_, fun st1 G hs1 hlv ↦ ?_, trivial⟩
  · rcases List.mem_cons.mp hp' with rfl | hp'
    exacts [(P.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm, hx p hp']
  · rcases List.mem_cons.mp hw' with rfl | hw'
    · show ByteWord _ (_ + BitVec.ofNat 64 0) _ _
      rw [bg, BitVec.add_zero]; exact got_label P.kept hsy
    rcases List.mem_cons.mp hw' with rfl | hw'
    · exact frame_in H hrs (.ofNat w0)
    rcases List.mem_cons.mp hw' with rfl | hw'
    · exact frame_in H hrs (.of w1 rfl)
    obtain ⟨x, hx', rfl⟩ := List.mem_map.mp hw'
    exact frame_in H hrs (.of (hf x hx') rfl)
  · simp only [wFree, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl <;> cases hp'
  · obtain ⟨P1, q1⟩ := hlv rfl
    obtain ⟨-, f1, -, r1, -, -⟩ := G.live rfl
    have hb : b.block z = [] := by rw [Buf.block, ite_eq_left (of_decide_eq_true (c0 G.conds.1).symm)]
    have k1 := P1.kept
    rw [hb, List.nil_append] at k1
    exact cont st1 σ' (G.stop _ rfl) ⟨k1, P1.rbp, P1.r13, P1.frame, hh, P1.own, P1.tr⟩ f1 (fun x hx q hq ↦ q1 q (P.kept.own_stk H (keep x hx) hq) fun h ↦ absurd rfl h) (allOf_intro fun p hp' ↦ less r1 p hp') hs1
  · obtain ⟨P1, q1⟩ := hlv rfl
    obtain ⟨-, f1, -, r1, -, -⟩ := G.live rfl
    have hb : b.block z = [(b.ptr, z * b.cap)] := by rw [Buf.block, ite_eq_right (of_decide_eq_false (c0 G.conds.1).symm)]
    have hst := G.stop _ rfl
    rw [hb, List.singleton_append] at P1
    refine Path.free_call H (psIn g m0) (hold' := hold) hfree hSr P1 hst.1 r1.1 (fun _ h ↦ h) hh hop hs1 fun st2 σ2 e2 P2 f2 o2 r2 s2 ↦ ?_
    exact cont st2 σ2 (e2.trans hst.2) P2 (f1.into f2 rfl) (fun x hx q hq ↦ (o2 x hx q hq).trans (q1 q (P.kept.own_stk H (keep x hx) hq) fun h ↦ absurd rfl h))
      (allOf_intro fun p hp' ↦ (r2 p.1 (hks p hp')).trans (less r1.2 p hp')) s2

theorem fams_env (H : Home') {m : MachineData} {t : Nat} (ht : t < 3) {W : EqBufs} {eq : SplitEq} {b V1 V2 : Buf} {values : Array E} {id idp : List (Nat × Nat)} {c : E} {q : BitVec 64} {rows pairs : Nat} (I : FamsIn m0 t W eq b values V1 id V2 idp c q rows pairs hold m) :
    Reads (TaskIn m0 hold (envF t)) (fun d ↦ FamsEnvAt (TaskIn m0 hold (envF t)) d (gf m0 1216) pairs rows id values c idp eq q) m.dmem := fun d' hd ↦ by
  have m1 : (1216, 64) ∈ envF t := by simp [envF]
  have m2 : (2448, 8) ∈ envF t := by simp [envF]
  have m3 : (2616, 8) ∈ envF t := by simp [envF]
  have m4 : (2128, 24) ∈ envF t := by simp [envF]
  have m5 : (tr t, 24) ∈ envF t := by simp [envF]
  have m6 : (1680, 24) ∈ envF t := by simp [envF]
  have m7 : (1344, 24) ∈ envF t := by simp [envF]
  have m8 : (1728, 80) ∈ envF t := by simp [envF]
  have m9 : (2936, 8) ∈ envF t := by simp [envF]
  have le := Nat.le_refl
  have u : ∀ {r : Nat × Nat} {o' v : Nat}, r ∈ envF t → r.1 ≤ o' → o' + 8 ≤ r.1 + r.2 → FW m0 m o' v → UsizeAt d' (gf m0 o') v := fun {r o' v} hr h1 h2 h ↦
    ProverAsm.Bus.X64.usizeAt_of_wordAt (Ag.word h (ag_frame hd hr h1 h2)) (h.2 ▸ wordOf_lt_pow _ _ 8)
  have e : ∀ {j v : Nat}, j < 8 → [2448, 2616, 2128, tr t, 1680, 1344, 1728, 2936].getD j 0 = v → PtrAt d' (off (gf m0 1216) (8 * j)) (gf m0 v) := fun {j v} hj hv ↦ by
    rw [off, ← gf_add, ← hv]
    exact u m1 (by simp only; omega) (by simp only; omega) (I.env j hj)
  obtain ⟨cap, x0, x1, x2, x3⟩ := I.vec
  have a : Ag m.dmem d' (gf m0 (tr t)) 24 := ag_frame hd m5 (le _) (le _)
  have hc : EsAt d' (gf m0 1680) [c] := Ag.es I.c (ag_frame hd m6 (le _) (le _))
  have hcb : [c].flatMap E.toBytes = c.toBytes := by simp
  have rng : ∀ {V : Buf} {l : List (Nat × Nat)}, RangesAt m.dmem V.ptr l → (∀ x ∈ V.block 16, x ∈ hold) → l.length ≤ V.cap → RangesAt d' V.ptr l := fun h1 h2 h3 ↦ Ag.ranges h1 fun i hi ↦ hd _ (.inl (buf_in h2 h3 (inRange_lt' hi)))
  have htr : tr t + 24 ≤ 3072 := by unfold tr; omega
  have e0 := e (j := 0) (by decide) rfl
  rw [Nat.mul_zero, show off (gf m0 1216) 0 = gf m0 1216 from BitVec.add_zero _] at e0
  exact ⟨gf m0 2448, gf m0 2616, gf m0 2128, gf m0 (tr t), gf m0 1680, gf m0 1344, gf m0 1728, gf m0 2936, e0, e (j := 1) (by decide) rfl, e (j := 2) (by decide) rfl, e (j := 3) (by decide) rfl, e (j := 4) (by decide) rfl, e (j := 5) (by decide) rfl,
    e (j := 6) (by decide) rfl, e (j := 7) (by decide) rfl, u m2 (le _) (le _) I.pairs, u m3 (le _) (le _) I.rows,
    ⟨V1.ptr, vec_of (I.id.1.keep (ag_frame hd m4 (le _) (le _))), rng I.id.2.1 I.id.2.2 I.id.1.le, in_frame m4 (le _) (le _), in_hold I.id.2.2 I.id.1.le⟩,
    ⟨b.ptr, ⟨by rw [Array.length_toList]; exact ⟨cap, Ag.usize x0 (a.head (by omega)), Ag.usize x1 (a.part (by omega)), Ag.usize x2 (a.part (by omega)), x3⟩,
      Ag.es I.values.1 fun i hi ↦ hd _ (.inl (buf_in I.values.2.2 I.values.2.1 (inRange_lt' (by rwa [Array.length_toList] at hi))))⟩, in_frame m5 (le _) (le _), in_hold I.values.2.2 I.values.2.1⟩,
    hcb ▸ hc.2, ⟨V2.ptr, vec_of (I.idp.1.keep (ag_frame hd m7 (le _) (le _))), rng I.idp.2.1 I.idp.2.2 I.idp.1.le, in_frame m7 (le _) (le _), in_hold I.idp.2.2 I.idp.1.le⟩,
    (weights_in H (weights_keep hd I.weights.1 I.weights.2 m8) I.weights.2 m8).1, u m9 (le _) (le _) I.dst,
    gf_wrap H (by decide), gf_wrap H (by decide), gf_wrap H (by decide), gf_wrap H (by decide), gf_wrap H htr, gf_wrap H (by decide), gf_wrap H (by decide), gf_wrap H (by decide), gf_wrap H (by decide),
    in_frame m1 (le _) (le _), in_frame m2 (le _) (le _), in_frame m3 (le _) (le _), in_frame m6 (le _) (le _), in_frame m9 (le _) (le _)⟩

/-- **A task's call**: the folds of its rows are in the block `(q, 96 * rows)` behind those of the tasks before, and its message is at 1472. -/
theorem task_call (H : Home') (hop : ∀ b ∈ openBlocks g.ps.heap, b ∈ σ.live) (Rt : RoAt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) m0 readOnly) (hT : TablesAt m0 S productsRodata) (hfs : FamsSpec rt Sr) (hSr : Sr + 3184 ≤ S) (ht : t < 3)
    (P : Path' wrF hold h0 lines (depth m0 + 8) l1 l2 σ' pv sp bytes st.data) (hpc : st.pc = Kraken.label! famsLabel) {W : EqBufs} {eq : SplitEq} {b V1 V2 : Buf} {s : Layer} {c : E} {q : BitVec 64} {rows pairs w : Nat}
    (I : FamsIn m0 t W eq b s.values V1 (coarsen s.ones 1) V2 (coarsen (coarsen s.ones 1) 1) c q rows pairs hold st.data) (hrep : Rep s.values s.ones s.logicalRows) (hso : Sorted s.ones) (h2 : s.logicalRows % 2 = 0)
    (hr : rows = (s.values.size / 4 + 1) / 2) (hpr : pairs = (rows + 1) / 2) (hw : 16 * w < pairs) (hlo : eq.loBits < 64) (hcov : EqCovers eq pairs) (hwr : 24 * s.values.size < 2 ^ 63)
    (hq : (q, 96 * rows) ∈ l1 ++ l2) (hn : (q, 96 * rows) ∉ hold) (hq8 : q.toNat % 8 = 0) (rdi : reg st.data .rdi = gf m0 1472) (rsi : reg st.data .rsi = gf m0 1216) (rdx : (reg st.data .rdx).toNat = w)
    (hes : EsAt st.data.dmem q (rowsTo s.values c (32 * w))) (hs : Reaches s0 st)
    (cont : ∀ st', st'.pc = retOf st.data → Path' wrF hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st'.data → FrSame m0 [(1472, 1568)] st.data.dmem st'.data.dmem → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) →
      OwnSame hold st.data.dmem st'.data.dmem → EsAt st'.data.dmem q (rowsTo s.values c (min (32 * (w + 1)) rows)) →
      MsgAt st'.data.dmem (gf m0 1472) (LayerState.foldAndMessageTask c eq s.values rows pairs (coarsen s.ones 1) (coarsen (coarsen s.ones 1) 1) w).2 → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hcm : (q, 96 * rows) ∈ l1 ++ pv.block 1 ++ l2 := (List.mem_append.mp hq).elim (fun h ↦ List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _)
  have frame_sc : ∀ {x : BitVec 64}, InRange (gf m0 1472) 96 x → scratchRet m0 S x := fun hx ↦ by
    obtain ⟨i, hi, e, -⟩ := gf_in hx (by decide)
    rw [e]
    exact gf_slot H hi
  have hnw : NoWrap q (96 * rows) := (own_seen H P.kept hcm).noWrap
  let out := famsOut q c eq s.values rows pairs (coarsen s.ones 1) (coarsen (coarsen s.ones 1) 1) w
  have hout : out.1 = off q (3072 * w) := rfl
  have hsz : out.2 = 96 * (min (32 * (w + 1)) rows - 32 * w) := by
    show 24 * _ = _
    rw [ProverAsm.Bus.X64.Products.Tramp.size_famsTask]
    omega
  have hO : ∀ r ∈ [(reg st.data .rdi, 96), out], OutIn m0 [(1472, 1568)] (q, 96 * rows) r := fun r hr' ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl
    · exact .inl ⟨1472, rdi, show 0 < 96 by decide, show 1472 + 96 ≤ 3072 by decide, .head _⟩
    · exact .inr ⟨3072 * w, hout, by rw [hsz]; simp only; omega⟩
  have hap : ([(reg st.data .rdi, 96), out] : List (BitVec 64 × Nat)).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 := by
    refine List.pairwise_cons.mpr ⟨fun r hr' ↦ ?_, List.pairwise_singleton _ _⟩
    rw [List.mem_singleton.mp hr', rdi]
    have hpart : NoWrap out.1 out.2 := by
      have := (own_seen H P.kept hcm).noWrap
      unfold NoWrap at this ⊢
      rw [hout, hsz, off, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 3072 * w) (by simp only at this; omega), Nat.mod_eq_of_lt (by simp only at this; omega)]
      simp only at this; omega
    refine Fragment.apart_of_disjoint (show 0 < 96 by decide) (by rw [hsz]; omega) (gf_wrap H (show 1472 + 96 ≤ 3072 by decide)) hpart fun x h1 h3 ↦ ?_
    refine P.kept.own_stk H hcm (q := x) ?_ (frame_sc h1)
    rw [hout] at h3
    have h4 : (x - off q (3072 * w)).toNat < out.2 := h3
    have e2 : x = q + BitVec.ofNat 64 (3072 * w + (x - off q (3072 * w)).toNat) := by rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact eq_add_off.symm
    rw [e2]
    exact inRange_lt' (by rw [hsz] at h4; simp only; omega)
  refine Path.out H (psIn g m0) hop P hSr (L1 := [(1472, 1568)]) (c := (q, 96 * rows)) (outs := fun m ↦ [(reg m .rdi, 96), out])
    (Q0 := fun m d ↦ MsgAt d (reg m .rdi) (LayerState.foldAndMessageTask c eq s.values rows pairs (coarsen s.ones 1) (coarsen (coarsen s.ones 1) 1) w).2 ∧
      EsAt d (off q (3072 * w)) (LayerState.foldAndMessageTask c eq s.values rows pairs (coarsen s.ones 1) (coarsen (coarsen s.ones 1) 1) w).1.toList)
    (hfs pairs rows (coarsen s.ones 1) s.values c (coarsen (coarsen s.ones 1) 1) eq q w (TaskIn m0 hold (envF t))) hpc hq hn hO (fun h1 h2' ↦ ?_) (by decide) hs fun st' a b' c' d e f g' h' ↦ ?_
  · obtain ⟨p1, p2⟩ := out_pre H P.kept hSr (Rt.sub fun _ h ↦ List.mem_append_right _ h) hT (L1 := [(1472, 1568)]) (F := envF t) (Pr := fun d ↦ FamsEnvAt (TaskIn m0 hold (envF t)) d (reg st.data .rsi) pairs rows (coarsen s.ones 1) s.values c (coarsen (coarsen s.ones 1) 1) eq q)
      hcm hn (fun b hb ↦ P.mem hb) hO hap (envF_ok t ht) (by rw [rsi]; exact fams_env H ht I) h1 h2'
    exact ⟨p1, rdx, hw, hwr, ProverAsm.Model.Gkr.sorted_coarsen hso 1, ProverAsm.Model.Gkr.sorted_coarsen (ProverAsm.Model.Gkr.sorted_coarsen hso 1) 1, hq8, hlo, hpr, hr, hcov, p2⟩
  · rw [rdi] at g'
    have hl : (rowsTo s.values c (32 * w)).length = 128 * w := by rw [rowsTo_length]; omega
    have hkeep : EsAt st'.data.dmem q (rowsTo s.values c (32 * w)) := Ag.es hes fun i hi ↦ by
      rw [hl] at hi
      have hin : InRange q (96 * rows) (q + BitVec.ofNat 64 i) := inRange_lt' (by omega)
      refine f _ hin fun ⟨r, hr', hx⟩ ↦ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · exact P.kept.own_stk H hcm hin (frame_sc (by rw [← rdi]; exact hx))
      · rw [hout] at hx
        have h3 : (q + BitVec.ofNat 64 i - off q (3072 * w)).toNat < out.2 := hx
        rw [hsz, off, add_sub_add_left_eq_sub] at h3
        have hb : 96 * rows < 2 ^ 64 := by unfold NoWrap at hnw; omega
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt (a := 3072 * w) (by omega)] at h3
        omega
    refine cont st' a b' c' d (fun x hx ↦ e x (P.mem hx) fun h ↦ hn (h ▸ hx)) ?_ g'.1 h'
    have h3 := famsTask_toList c eq s hrep hso h2 pairs (by rw [← hr, hpr]) (coarsen (coarsen s.ones 1) 1) w
    rw [← hr] at h3
    have h4 := g'.2
    rw [h3] at h4
    have h5 : min (32 * (w + 1)) rows = 32 * w + (min (32 * w + 32) rows - 32 * w) := by omega
    rw [h5, rowsTo_add]
    refine ProverAsm.Bus.X64.FoldWindow.esAt_append hkeep (by rw [hl, show 24 * (128 * w) = 3072 * w by omega]; exact h4) ?_
    have h6 : (List.flatMap (foldRowList s.values c) (List.range' (32 * w) (min (32 * w + 32) rows - 32 * w))).length = 4 * (min (32 * w + 32) rows - 32 * w) := by
      have := rowsTo_length s.values c (32 * w + (min (32 * w + 32) rows - 32 * w))
      rw [rowsTo_add, List.length_append, rowsTo_length] at this
      omega
    rw [hl, h6]
    unfold NoWrap at hnw ⊢
    omega

end

#guard_axioms free_at
#guard_axioms task_call

end ProverAsm.Bus.X64.Products.Round.Scal
