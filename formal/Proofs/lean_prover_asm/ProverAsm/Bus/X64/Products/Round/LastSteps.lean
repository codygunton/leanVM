module

public import ProverAsm.Bus.X64.Products.Round.LastTree
public import ProverAsm.Bus.X64.Products.Round.LastCuts
public import ProverAsm.Bus.X64.Products.Kit.PathOut
import ProverAsm.Bus.X64.Products.Round.LastWalks
import ProverAsm.Bus.X64.Products.Kit.Kept
import ProverAsm.Bus.X64.Products.Kit.WalkRo
import ProverAsm.Runtime.Fragment
import ProverAsm.Bus.X64.Products.Kit.Stage
import ProverAsm.Bus.X64.Products.Keep
import ProverAsm.Bus.X64.Products.Scalars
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
# The last round's fold of a tree: a buffer's free, the pair of rows, the odd row

- `free_hdr`: a buffer whose `Vec` is in the tree's state is freed, if it has a block.
- `win_call`: the closure of `fold_scalars` folds the pairs of rows from `base` on into a held block.
- `odd_row`: the code folds the one row that has no partner.
-/

namespace ProverAsm.Bus.X64.Products.Round.Last

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Statement.Transcript ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame
open ProverAsm.Bus.X64.Products.Two (stay_in eq_dec in_frame ag_frame in_hold vec_of buf_in)
open ProverAsm.Bus.X64.Products.Two.Odd (con_seen conA el_word)
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Model.Gkr (Sorted LayerState)
open ProverX64V3Clmul.Bus.GkrProveProductsWith (jumpTargets)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- The places of the frame that the closure reads. -/
def envF (o : Nat) : List (Nat × Nat) := [(2128, 16), (1680, 16), (1472, 24), (1216, 24), (o, 24)]

end

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 h0 : MachineData} {k : Nat} {s0 st : MachineState}
  {lines : Nat → BitVec 64 × Nat} {R : MachineState → Prop} {l1 l2 hold : List (BitVec 64 × Nat)} {pv : VecHdr} {sp : Sponge} {bytes : List UInt8} {L : List (Nat × Nat)} {t : Nat}

local notation "Path'" => Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 Reg64.rdx) g.ps
local notation "Home'" => Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0

/-- **A buffer's free**, if it has a block. -/
theorem free_hdr (H : Home') (hp : Placed productsCode k) (hfree : FreeSpec rt Sr) (hSr : Sr + 3184 ≤ S) (hop : ∀ b ∈ openBlocks g.ps.heap, b ∈ σ.live) {i ret nxt o z : Nat}
    (hw : walkOk productsCode jumpTargets cuts (atFree t i ret o) (wFree t ret nxt) = true ∧ stays [] (wFree t ret nxt) = true) {b : Buf} (P : Path' L hold h0 lines (depth m0) l1 (b.block z ++ l2) σ' pv sp bytes st.data)
    (hh : ∀ x ∈ hold, x ∈ l1 ++ l2) (w0 : FW m0 st.data o b.cap) (w1 : FW m0 st.data (o + 8) b.ptr.toNat) (hbx : reg st.data .rbx = gf m0 (tr t)) (hpc : st.pc = Host.addrOf (k + i)) (hs : Reaches s0 st)
    (cont : ∀ st' σ'', (st'.pc = Host.addrOf (k + nxt) ∨ st'.pc = Host.addrOf (k + ret)) → Path' L hold h0 lines (depth m0) l1 l2 σ'' pv sp bytes st'.data → FrSame m0 [] st.data.dmem st'.data.dmem →
      OwnSame (l1 ++ pv.block 1 ++ l2) st.data.dmem st'.data.dmem → reg st'.data .rbx = gf m0 (tr t) → reg st'.data .r12 = reg st.data .r12 → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hsy : "free" ∈ runtimeSyms := by decide +kernel
  have hN : b.cap < 2 ^ 64 := w0.2 ▸ wordOf_lt_pow _ _ 8
  let vs : List (BitVec 64) := [gotAddr "free", 0, BitVec.ofNat 64 b.cap, b.ptr]
  have hrs : (atFree t i ret o).regions (ghosts m0 vs) = frameReg m0 :: [(gotAddr "free", 8)] := rfl
  have bg : ((atFree t i ret o).envAt k (ghosts m0 vs) st.data).base 1 = gotAddr "free" := base_at (i := 0) hrs rfl
  have c0 : ∀ {u : Bool}, (SBool.cmp .eq .W64 (.var 20) (.lit 0)).eval ((atFree t i ret o).envAt k (ghosts m0 vs) st.data) = u → u = decide (b.cap = 0) := fun {u} h ↦ by
    have h1 : CmpOp.eq.apply .W64 (BitVec.ofNat 64 b.cap) (BitVec.ofNat 64 0) = u := h
    rw [← h1, eq_dec]
    congr 1
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN]
    rfl
  have keep : ∀ x ∈ l1 ++ pv.block 1 ++ l2, x ∈ l1 ++ pv.block 1 ++ (b.block z ++ l2) := fun x hx ↦ (List.mem_append.mp hx).elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ (List.mem_append_right _ h)
  refine P.want H (psIn g m0) hp (c := (0, 0)) hw.1 (stay_in hw.2 rfl) hrs (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact got_seen H P.kept hsy) (List.pairwise_singleton _ _) hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_)
    (fun p hp' ↦ by rw [List.mem_singleton.mp hp']; exact bg) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (.inl rfl) (fun w hw' p hp' ↦ ?_) hs ⟨fun st1 G hs1 hlv ↦ ?_, fun st1 G hs1 hlv ↦ ?_, trivial⟩
  · simp only [atFree, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    exacts [(P.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm, hbx.trans (frame_ptr H hrs _).symm]
  · simp only [atFree, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl
    · rw [bg, BitVec.add_zero]; exact got_label P.kept hsy
    exacts [frame_in H hrs (.ofNat w0), frame_in H hrs (.of w1 rfl)]
  · simp only [wFree, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl <;> cases hp'
  · obtain ⟨P1, q1⟩ := hlv rfl
    obtain ⟨-, f1, -, r1, -, -⟩ := G.live rfl
    have hb : b.block z = [] := by rw [Buf.block, ite_eq_left (of_decide_eq_true (c0 G.conds.1).symm)]
    have k1 := P1.kept
    rw [hb, List.nil_append] at k1
    exact cont st1 σ' (.inl (G.stop _ rfl)) ⟨k1, P1.rbp, P1.r13, P1.frame, hh, P1.own, P1.tr⟩ f1 (fun x hx q hq ↦ q1 q (P.kept.own_stk H (keep x hx) hq) fun h ↦ absurd rfl h) (r1.1.trans (frame_ptr H hrs _)) r1.2.1 hs1
  · obtain ⟨P1, q1⟩ := hlv rfl
    obtain ⟨-, f1, -, r1, -, -⟩ := G.live rfl
    have hb : b.block z = [(b.ptr, z * b.cap)] := by rw [Buf.block, ite_eq_right (of_decide_eq_false (c0 G.conds.1).symm)]
    have hst := G.stop _ rfl
    rw [hb, List.singleton_append] at P1
    refine Path.free_call H (psIn g m0) (hold' := hold) hfree hSr P1 hst.1 r1.1 (fun _ h ↦ h) hh hop hs1 fun st2 σ2 e2 P2 f2 o2 r2 s2 ↦ ?_
    exact cont st2 σ2 (.inr (e2.trans hst.2)) P2 (f1.into f2 rfl) (fun x hx q hq ↦ (o2 x hx q hq).trans (q1 q (P.kept.own_stk H (keep x hx) hq) fun h ↦ absurd rfl h))
      ((r2 .rbx rfl).trans (r1.2.1.trans (frame_ptr H hrs _))) ((r2 .r12 rfl).trans r1.2.2.1) s2

/-- What the closure reads: the state's rows, the halved runs' `Vec`, the challenge and the pointers to them. -/
structure WinIn (m0 : MachineData) (o : Nat) (b : Buf) (values : Array E) (V : Buf) (id : List (Nat × Nat)) (c : E) (hold : List (BitVec 64 × Nat)) (m : MachineData) : Prop where
  vec : VecAt m.dmem (gf m0 o) b.ptr values.size
  values : EsAt m.dmem b.ptr values.toList ∧ values.size ≤ b.cap ∧ ∀ x ∈ b.block 24, x ∈ hold
  id : V.At m.dmem (gf m0 1472) id.length ∧ RangesAt m.dmem V.ptr id ∧ ∀ x ∈ V.block 16, x ∈ hold
  c : EsAt m.dmem (gf m0 1216) [c]
  w0 : FW m0 m 2128 (gf m0 1472).toNat
  w1 : FW m0 m 2136 (gf m0 1680).toNat
  w2 : FW m0 m 1680 (gf m0 o).toNat
  w3 : FW m0 m 1688 (gf m0 1216).toNat

theorem win_env (H : Home') {m : MachineData} {o : Nat} (ho : o + 24 ≤ 3072) {b V : Buf} {values : Array E} {id : List (Nat × Nat)} {c : E} (I : WinIn m0 o b values V id c hold m) :
    Reads (TaskIn m0 hold (envF o)) (fun d ↦ FoldWindowEnvAt (TaskIn m0 hold (envF o)) d (gf m0 2128) id values c) m.dmem := fun d' hd ↦ by
  have m1 : (2128, 16) ∈ envF o := .head _
  have m2 : (1680, 16) ∈ envF o := .tail _ (.head _)
  have m3 : (1472, 24) ∈ envF o := .tail _ (.tail _ (.head _))
  have m4 : (1216, 24) ∈ envF o := .tail _ (.tail _ (.tail _ (.head _)))
  have m5 : (o, 24) ∈ envF o := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  have u : ∀ {r : Nat × Nat} {o' v : Nat}, r ∈ envF o → r.1 ≤ o' → o' + 8 ≤ r.1 + r.2 → FW m0 m o' v → UsizeAt d' (gf m0 o') v := fun {r o' v} hr h1 h2 h ↦
    ProverAsm.Bus.X64.usizeAt_of_wordAt (Ag.word h (ag_frame hd hr h1 h2)) (h.2 ▸ wordOf_lt_pow _ _ 8)
  have le := Nat.le_refl
  obtain ⟨cap, x0, x1, x2, x3⟩ := I.vec
  have a : Ag m.dmem d' (gf m0 o) 24 := ag_frame hd m5 (le _) (le _)
  have hc : EsAt d' (gf m0 1216) [c] := Ag.es I.c (ag_frame hd m4 (le _) (le _))
  have hcb : [c].flatMap E.toBytes = c.toBytes := by simp
  refine ⟨gf m0 1472, gf m0 1680, gf m0 o, gf m0 1216, u m1 (le _) (by decide) I.w0, by rw [off, ← gf_add]; exact u m1 (by decide) (le _) I.w1, u m2 (le _) (by decide) I.w2, by rw [off, ← gf_add]; exact u m2 (by decide) (le _) I.w3,
    ⟨V.ptr, vec_of (I.id.1.keep (ag_frame hd m3 (le _) (le _))), Ag.ranges I.id.2.1 fun i hi ↦ hd _ (.inl (buf_in I.id.2.2 I.id.1.le (inRange_lt' hi))), in_frame m3 (le _) (le _), in_hold I.id.2.2 I.id.1.le⟩,
    ⟨b.ptr, ⟨by rw [Array.length_toList]; exact ⟨cap, Ag.usize x0 (a.head (by omega)), Ag.usize x1 (a.part (by omega)), Ag.usize x2 (a.part (by omega)), x3⟩,
      Ag.es I.values.1 fun i hi ↦ hd _ (.inl (buf_in I.values.2.2 I.values.2.1 (inRange_lt' (by rwa [Array.length_toList] at hi))))⟩, in_frame m5 (le _) (le _), in_hold I.values.2.2 I.values.2.1⟩,
    hcb ▸ hc.2, gf_wrap H (by decide), gf_wrap H (by decide), gf_wrap H (by decide), gf_wrap H ho, gf_wrap H (by decide), in_frame m1 (le _) (le _), in_frame m2 (le _) (le _), in_frame m4 (le _) (le _)⟩

/-- **The closure folds `n` pairs of rows** into the block `(q, nq)`. -/
theorem win_call (H : Home') (hop : ∀ b ∈ openBlocks g.ps.heap, b ∈ σ.live) (Rt : RoAt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) m0 readOnly) (hT : TablesAt m0 S productsRodata) (hfw : FoldWindowSpec rt Sr) (hSr : Sr + 3184 ≤ S)
    (P : Path' L hold h0 lines (depth m0 + 8) l1 l2 σ' pv sp bytes st.data) (hpc : st.pc = Kraken.label! foldWindowLabel) {q : BitVec 64} {nq o base n : Nat} (ho : o + 24 ≤ 3072) {b V : Buf} {values : Array E} {id : List (Nat × Nat)} {c : E}
    (I : WinIn m0 o b values V id c hold st.data) (hq : (q, nq) ∈ l1 ++ l2) (hn : (q, nq) ∉ hold) (hq8 : q.toNat % 8 = 0) (rdi : reg st.data .rdi = gf m0 2128) (rsi : (reg st.data .rsi).toNat = base) (rdx : reg st.data .rdx = q)
    (rcx : (reg st.data .rcx).toNat = 4 * n) (hle : 24 * (4 * n) ≤ nq) (h2 : 2 * (base + n) ≤ values.size / 4) (hwr : 24 * values.size < 2 ^ 63) (hso : Sorted id) (hs : Reaches s0 st)
    (cont : ∀ st', st'.pc = retOf st.data → Path' L hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st'.data → FrSame m0 [] st.data.dmem st'.data.dmem → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) →
      (∀ b ∈ l1 ++ pv.block 1 ++ l2, b ≠ (q, nq) → ∀ x, InRange b.1 b.2 x → st'.data.dmem.get? x = st.data.dmem.get? x) → EsAt st'.data.dmem q (LayerState.foldedRows values c id base n).toList → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hcm : (q, nq) ∈ l1 ++ pv.block 1 ++ l2 := (List.mem_append.mp hq).elim (fun h ↦ List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _)
  have hO : ∀ r ∈ [(reg st.data .rdx, 24 * (4 * n))], OutIn m0 [] (q, nq) r := fun r hr ↦ by
    rw [List.mem_singleton.mp hr]
    exact .inr ⟨0, by rw [rdx, off, BitVec.add_zero], by simpa using hle⟩
  refine Path.out H (psIn g m0) hop P hSr (L1 := []) (c := (q, nq)) (outs := fun m ↦ [(reg m .rdx, 24 * (4 * n))]) (Q0 := fun m d ↦ EsAt d (reg m .rdx) (LayerState.foldedRows values c id base n).toList) (hfw id values c base n (TaskIn m0 hold (envF o))) hpc hq hn hO
    (fun h1 h2' ↦ ?_) rfl hs fun st' a b' c' d e _ f g' ↦ cont st' a b' c' d e (by rwa [rdx] at f) g'
  have hF : ∀ r ∈ envF o, r.1 + r.2 ≤ 3072 := fun r hr ↦ by
    simp only [envF, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
  obtain ⟨p1, p2⟩ := out_pre H P.kept hSr (Rt.sub fun _ h ↦ List.mem_append_right _ h) hT (L1 := []) (F := envF o) (Pr := fun d ↦ FoldWindowEnvAt (TaskIn m0 hold (envF o)) d (reg st.data .rdi) id values c) hcm hn (fun b hb ↦ P.mem hb) hO (List.pairwise_singleton _ _)
    (fun r hr ↦ ⟨hF r hr, fun _ h ↦ by cases h⟩) (by rw [rdi]; exact win_env H ho I) h1 h2'
  refine ⟨p1, rsi, rcx, h2, hwr, hso, by rw [rdx]; exact hq8, ?_⟩
  have e : (fun p ↦ scratchRet st.data Sr p ∨ InRange (reg st.data .rdx) (24 * (4 * n)) p) = fun p ↦ scratchRet st.data Sr p ∨ InRegions [(reg st.data .rdx, 24 * (4 * n))] p := by
    funext p; simp [InRegions]
  rw [e]
  exact p2

/-- What is wanted of the odd row's leaf: the twelve words that it stores. -/
def oddW (t : Nat) (lf : Leaf) : Want :=
  { stop := some (.at 6056), regs := [(.rbp, .reg .rbp), (.r13, .lit 576460752303423488), (.rbx, at0 (tr t)), (.r12, .ptr 2 0)], wrR := [(2, 0, 96)], wordsR := (List.range 12).map fun i ↦ (2, 8 * i, memW lf.S i) }

omit [Host] in
/-- **The odd row's walk.** -/
theorem odd_walk (ht : t < 3) : ∃ lf : Leaf, walkOk productsCode jumpTargets cuts (odd t) [oddW t lf] = true ∧ ∀ i < 12, FoldWord.foldOk (memW lf.S i) (25 + i) (i % 3) (fun m ↦ .var (22 + m)) (oneD (i / 3)) = true := by
  have h := odd_leaf t ht
  cases hr : run productsCode jumpTargets cuts (odd t).i (odd t).S with
  | none => rw [hr] at h; cases h
  | some l =>
    rw [hr] at h
    match l, h with
    | [lf], h =>
      simp only [oddOk, oddOk.PathLeaf', Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
      obtain ⟨⟨⟨h1, h2, ⟨h3, h4⟩, h5⟩, h6, h7, h8⟩, h9⟩ := h
      refine ⟨lf, ?_, fun i hi ↦ (h9 i hi).2⟩
      unfold walkOk
      rw [hr]
      simp only [oddW, Want.ok, Want.fits, Want.sp, Want.lims, h1, h3, h4, h5, h6, h7, h8, Kit.retOk, List.all_cons, List.all_nil, List.any_cons, List.any_nil, List.map_nil, List.nil_append, List.all_map, decide_true, Bool.and_true, Bool.or_false,
        Bool.false_or, Bool.true_and, beq_self_eq_true, Bool.and_eq_true, List.all_eq_true, List.mem_range, Function.comp, Bool.false_eq_true, ite_false]
      exact ⟨fun i hi ↦ (h9 i hi).1, by decide, by show Nat.ble 96 96 = true; decide⟩

set_option maxHeartbeats 1000000 in
/-- **The odd row is folded** against the identity. -/
theorem odd_row (H : Home') (hp : Placed productsCode k) (Rt : RoAt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) m0 readOnly) (hT : TablesAt m0 S productsRodata) (ht : t < 3)
    (P : Path' L hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st.data) {q : BitVec 64} {nq : Nat} (hnq : 96 ≤ nq) (hq : (q, nq) ∈ l1 ++ l2) (hn : (q, nq) ∉ hold) {b : Buf} (hb : ∀ x ∈ b.block 24, x ∈ hold) {values : Array E} (h4 : values.size = 4)
    (hle : 4 ≤ b.cap) (hv : EsAt st.data.dmem b.ptr values.toList) {c : E} (hc : EsAt st.data.dmem (gf m0 1216) [c]) (w0 : FW m0 st.data 40 4) (w1 : FW m0 st.data (tr t + 8) b.ptr.toNat) (w2 : FW m0 st.data (tr t + 16) 4)
    (hbx : reg st.data .rbx = gf m0 (tr t)) (h12 : reg st.data .r12 = q) (h13 : reg st.data .r13 = BitVec.ofNat 64 (2 ^ 59)) (h14 : reg st.data .r14 = BitVec.ofNat 64 0) (h15 : reg st.data .r15 = BitVec.ofNat 64 4) (hpc : st.pc = Host.addrOf (k + 5658))
    (hs : Reaches s0 st)
    (cont : ∀ st', st'.pc = Host.addrOf (k + 6056) → Path' L hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st'.data → FrSame m0 [] st.data.dmem st'.data.dmem →
      (∀ x, ¬ scratchRet m0 S x → ¬ InRange q nq x → st'.data.dmem.get? x = st.data.dmem.get? x) → EsAt st'.data.dmem q ((List.range 4).map fun i ↦ ProverAsm.Model.Gkr.interp (values.getD i 0) 1 c) →
      reg st'.data .rbx = gf m0 (tr t) → reg st'.data .r12 = q → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨lf, hw, hf⟩ := odd_walk ht
  have hqm : (q, nq) ∈ l1 ++ pv.block 1 ++ l2 := (List.mem_append.mp hq).elim (fun h ↦ List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _)
  have hbh : (b.ptr, 24 * b.cap) ∈ hold := hb _ (by rw [Buf.block, ite_eq_right (by omega)]; exact List.mem_singleton_self _)
  have hbm := P.mem hbh
  have hne : (b.ptr, 24 * b.cap) ≠ (q, nq) := fun e ↦ hn (e ▸ hbh)
  obtain ⟨s5, a5, v5⟩ := con_seen H P.kept Rt hT (j := 5) (by decide) (by rw [Two.Odd.con_len.1]; decide)
  obtain ⟨s8, -, v8⟩ := con_seen H P.kept Rt hT (j := 8) (by decide) (by rw [Two.Odd.con_len.2.2.2]; decide)
  have hro : ∀ j ∈ [5, 8], ∀ x, InRange (conA j) (Two.Odd.con j).2.length x → InRegions readOnly x := fun j hj x hx ↦
    ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨Two.Odd.con j, Two.Odd.con_mem j (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢; omega), rfl⟩), hx⟩
  have r5 := hro 5 (by decide)
  have r8 := hro 8 (by decide)
  rw [Two.Odd.con_len.1] at s5 r5; rw [Two.Odd.con_len.2.2.2] at s8 r8; rw [Two.Odd.con_align.1] at a5
  have s1 : Seen S m0 st.data.dmem (b.ptr, 96) := by
    have := (own_seen H P.kept hbm).part (o := 0) (k := 96) (by simp only; omega) (by decide)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have s2 : Seen S m0 st.data.dmem (q, 96) := by
    have := (own_seen H P.kept hqm).part (o := 0) (k := 96) (by simp only; omega) (by decide)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have i1 : ∀ x, InRange b.ptr 96 x → InRange b.ptr (24 * b.cap) x := fun x h ↦ Nat.lt_of_lt_of_le h (by omega)
  have i2 : ∀ x, InRange q 96 x → InRange q nq x := fun x h ↦ Nat.lt_of_lt_of_le h hnq
  let vs : List (BitVec 64) := [b.ptr, q, conA 8, conA 5, lwk 0 c, lwk 1 c, lwk 2 c] ++ (List.range 12).map fun i ↦ lwk (i % 3) (values.getD (i / 3) 0)
  have gv : ∀ i < 12, ghosts m0 vs (25 + i) = lwk (i % 3) (values.getD (i / 3) 0) := fun i hi ↦ by interval_cases i <;> rfl
  have gc : ∀ m < 3, ghosts m0 vs (22 + m) = lwk m c := fun m hm ↦ by interval_cases m <;> rfl
  let rs : List (BitVec 64 × Nat) := [(b.ptr, 96), (q, 96), (conA 8, 8), (conA 5, 32)]
  have hrs : (odd t).regions (ghosts m0 vs) = frameReg m0 :: rs := rfl
  have b1 : ((odd t).envAt k (ghosts m0 vs) st.data).base 1 = b.ptr := base_at (i := 0) hrs rfl
  have b2 : ((odd t).envAt k (ghosts m0 vs) st.data).base 2 = q := base_at (i := 1) hrs rfl
  have b3 : ((odd t).envAt k (ghosts m0 vs) st.data).base 3 = conA 8 := base_at (i := 2) hrs rfl
  have b4 : ((odd t).envAt k (ghosts m0 vs) st.data).base 4 = conA 5 := base_at (i := 3) hrs rfl
  have hseen : ∀ r ∈ rs, Seen S m0 st.data.dmem r := fun r hr ↦ by
    simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    exacts [s1, s2, s8, s5]
  have hwf : ((odd t).envAt k (ghosts m0 vs) st.data).WFRo := ro_wf H P.kept hrs hseen fun i j hij hj ↦ by
    have hj' : j < 4 := hj
    have p96 : 0 < 96 := by decide
    interval_cases j <;> interval_cases i
    · exact .inr (Fragment.apart_of_disjoint p96 p96 s1.noWrap s2.noWrap fun x h1 h2 ↦ hne (own_eq P.kept hbm hqm (i1 x h1) (i2 x h2)))
    · exact .inl ⟨show 1 ∈ [1, 3, 4] by decide, show 3 ∈ [1, 3, 4] by decide⟩
    · exact .inr (Fragment.apart_of_disjoint p96 (show 0 < 8 by decide) s2.noWrap s8.noWrap fun x h1 h2 ↦ ro_own P.kept Rt hqm (r8 x h2) (i2 x h1))
    · exact .inl ⟨show 1 ∈ [1, 3, 4] by decide, show 4 ∈ [1, 3, 4] by decide⟩
    · exact .inr (Fragment.apart_of_disjoint p96 (show 0 < 32 by decide) s2.noWrap s5.noWrap fun x h1 h2 ↦ ro_own P.kept Rt hqm (r5 x h2) (i2 x h1))
    · exact .inl ⟨show 3 ∈ [1, 3, 4] by decide, show 4 ∈ [1, 3, 4] by decide⟩
  refine want_walk_wf H P.kept hp hw hrs hwf hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun p hp' ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun p hp' ↦ ?_) (fun w hw' p hp' b' n hb' x hx ↦ ?_) hs ⟨fun st1 G hs1 ↦ ?_, trivial⟩
  · simp only [odd, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(P.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm, hbx.trans (frame_ptr H hrs _).symm, h12.trans (Build.ptr0 (i := 1) hrs rfl).symm, h13, h14, h15]
  · rcases List.mem_append.mp hw' with hw' | hw'
    · rcases List.mem_append.mp hw' with hw' | hw'
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
        rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [frame_in H hrs (.ofNat w0), frame_in H hrs (.of w1 (by rw [Build.ptr0 (i := 0) hrs rfl])), frame_in H hrs (.ofNat w2), frame_in H hrs (.of (es_frame hc (e := 0) (m := 0) Nat.one_pos (by decide)) rfl),
          frame_in H hrs (.of (es_frame hc (e := 0) (m := 1) Nat.one_pos (by decide)) rfl), frame_in H hrs (.of (es_frame hc (e := 0) (m := 2) Nat.one_pos (by decide)) rfl)]
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw'
        have hi := List.mem_range.mp hi
        show ByteWord st.data.dmem (((odd t).envAt k (ghosts m0 vs) st.data).base 1 + BitVec.ofNat 64 (8 * i)) 8 (ghosts m0 vs (25 + i))
        have h1 := el_word hv (i := i / 3) (j := i % 3) (by omega) (Nat.mod_lt _ (by decide))
        rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * (i / 3) + 8 * (i % 3) = 8 * i by omega] at h1
        rw [b1, gv i hi]
        exact .of h1 rfl
    · have w5 : ∀ u < 4, ByteWord st.data.dmem (((odd t).envAt k (ghosts m0 vs) st.data).base 4 + BitVec.ofNat 64 (8 * u)) 8 (BitVec.ofNat 64 ((Two.Odd.conV 5).getD u 0)) := fun u hu ↦ by rw [b4]; exact v5 u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl | rfl | rfl
      · rw [b3]; exact v8 0 (by decide)
      exacts [w5 0 (by decide), w5 1 (by decide), w5 2 (by decide), w5 3 (by decide)]
  · simp only [odd, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · rw [b3, conA, Two.Odd.con_label.2.2.2]
    · rw [b4, conA, Two.Odd.con_label.1]
  · rw [List.mem_singleton.mp hp']
    exact Build.align_ok b4 (.inl ⟨a5, rfl⟩)
  · rw [List.mem_singleton.mp hw'] at hp'
    rw [List.mem_singleton.mp hp'] at hb'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (q, 96) = some (b', n) from hb'))
    exact .inr ⟨(q, nq), hqm, i2 x hx⟩
  obtain ⟨k1, f1, q1, r1, -, w3⟩ := G.live rfl
  have same : ∀ x, ¬ scratchRet m0 S x → ¬ InRange q nq x → st1.data.dmem.get? x = st.data.dmem.get? x := fun x h1 h2 ↦ q1 x h1 fun p hp' b' n hb' hx ↦ by
    rw [List.mem_singleton.mp hp'] at hb' hx
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (q, 96) = some (b', n) from hb'))
    exact h2 (i2 x ((inRange_iff s2.noWrap).mpr (by simp only at hx ⊢; omega)))
  refine cont st1 (G.stop _ rfl) (P.wrote H (psIn g m0) k1 r1.1 (r1.2.1.trans h13.symm) f1 (by unfold within; rfl) hq hn same) f1 same ?_ (r1.2.2.1.trans (frame_ptr H hrs _)) (r1.2.2.2.1.trans (Build.ptr0 (i := 1) hrs rfl)) hs1
  -- The twelve limbs.
  refine esAt_of_words (by rw [List.length_map, List.length_range]; exact s2.noWrap) fun e he m hm ↦ ?_
  rw [List.length_map, List.length_range] at he
  have h1 := mem_of_allOf w3 (List.mem_map.mpr ⟨3 * e + m, List.mem_range.mpr (by omega), rfl⟩) q 96 rfl
  have h2 := FoldWord.foldOk_eval (env := (odd t).envAt k (ghosts m0 vs) st.data) (hf (3 * e + m) (by omega))
  rw [show 8 * (3 * e + m) = 24 * e + 8 * m by omega] at h1
  have e1 : ((List.range 4).map fun i ↦ ProverAsm.Model.Gkr.interp (values.getD i 0) 1 c).getD e 0 = ProverAsm.Model.Gkr.interp (values.getD e 0) 1 c := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range he]; rfl
  rw [e1]
  suffices hx : (memW lf.S (3 * e + m)).eval ((odd t).envAt k (ghosts m0 vs) st.data) = lwk m (ProverAsm.Model.Gkr.interp (values.getD e 0) 1 c) by rw [← hx]; exact h1
  rw [h2, show (3 * e + m) % 3 = m by omega, show (3 * e + m) / 3 = e by omega]
  have hl : ∀ m < 3, lwk m (1 : E) = if m = 0 then 1#64 else 0#64 := by decide +kernel
  rw [← FoldWord.interp_limb (env := (odd t).envAt k (ghosts m0 vs) st.data) hm (Y := fun m ↦ .var (22 + m)) (D := oneD e) (lo := values.getD e 0) (hi := 1) (y := c) (fun m hm ↦ gc m hm) fun m' hm' ↦ ?_]
  · refine congrArg (· ^^^ _) ?_
    exact (gv (3 * e + m) (by omega)).trans (by rw [show (3 * e + m) % 3 = m by omega, show (3 * e + m) / 3 = e by omega])
  · have h3 := gv (3 * e + m') (by omega)
    rw [show (3 * e + m') % 3 = m' by omega, show (3 * e + m') / 3 = e by omega] at h3
    rw [hl m' hm', ← h3]
    by_cases h0 : m' = 0
    · subst h0
      show BinOp.apply .xor .W64 (ghosts m0 vs (25 + 3 * e)) (BitVec.ofNat 64 1) = _
      rw [ite_eq_left rfl, ProverAsm.Bus.X64.ProductsInto.Kernel.xor64]
      rfl
    · rw [ite_eq_right h0, oneD, ite_eq_right h0, BitVec.xor_zero]
      show ghosts m0 vs (25 + 3 * e + m') = _
      rw [Nat.add_assoc]

end

#guard_axioms odd_row
#guard_axioms free_hdr
#guard_axioms win_call

end ProverAsm.Bus.X64.Products.Round.Last
