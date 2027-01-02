module

public import ProverAsm.Bus.X64.Products.Round.ScalBegin
public import ProverAsm.Bus.X64.Products.Round.LastEnd
import ProverAsm.Bus.X64.Products.Round.LastTree
import ProverAsm.Bus.X64.Products.Two.Room
import all ProverAsm.Bus.X64.Products.Two.Room
import ProverAsm.Bus.X64.Products.Kit.PathRo
import ProverAsm.Bus.X64.Products.Two.ScalFacts
import ProverAsm.Bus.X64.Products.Kit.Cmp
import ProverAsm.Bus.X64.Products.Two.RunsFacts
import ProverAsm.Bus.X64.LayoutTables.Pair.Facts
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
# The fold of a tree below 1024 rows: after the loop over the tasks (7028 to 6371 or 7336)

`end_tree`: the old values, the old runs and the pairs' runs are freed, the folded tree goes into its state, and its next message to its place.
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


open ProverAsm.Bus.X64.Products.Two (usize_fw word_nat runs_few zero_eval)
open ProverAsm.Bus.X64.Products.Begin (ofNat_word add64)
open ProverAsm.Bus.X64.Products.Round.Last (oldV oldO)
open ProverAsm.Bus.X64.Products.Round (foldBufs fold_state)
open ProverAsm.Bus.X64.Products.Two (msg_at)
open ProverAsm.Model.Gkr (fullT)


set_option Elab.async false

/-- What the steps write leaves the words that later steps read. -/
theorem end_clear : ∀ t < 3, within (wr t) (wr t) = true ∧ clear [(1472, 1496), (tr t, tr t + 24), (tr t + 96, tr t + 104)] (tr t + 72) 24 = true ∧ clear [(tr t + 72, tr t + 96)] (tr t) 24 = true ∧ clear [(tr t + 72, tr t + 96)] (tr t + 96) 8 = true ∧
    clear [(672 + 96 * t, 672 + 96 * t + 96)] (tr t) 104 = true ∧ clear (wr t) (tr t + 24) 48 = true ∧
    ∀ o ∈ [464, 1344, 1352, 1440] ++ accOff, clear [(1472, 1496), (tr t, tr t + 24), (tr t + 96, tr t + 104)] o 8 = true ∧ clear [(tr t + 72, tr t + 96)] o 8 = true ∧ o + 8 ≤ 3072 := by decide

theorem keep_saved : ∀ t < 3, (∀ p ∈ keep1 t, calleeSaved p.1 = true) ∧ ∀ p ∈ keep2 t, calleeSaved p.1 = true := by decide

theorem half_num : ∀ n < 1024, BinOp.apply .shr .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (n / 2) := by decide +kernel

/-- The blocks at each free, the one to be freed first. -/
theorem perm1 (O N : List (BitVec 64 × Nat)) (V1 V2 : List (BitVec 64 × Nat)) (x : BitVec 64 × Nat) (rst : List (BitVec 64 × Nat)) : (O ++ (V2 ++ (V1 ++ (x :: (N ++ rst))))).Perm (V2 ++ (V1 ++ (x :: (O ++ (N ++ rst))))) := by
  rw [List.perm_iff_count]
  intro a
  simp only [List.count_append, List.count_cons]
  omega

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 h0 : MachineData} {k : Nat} {s0 st : MachineState}
  {lines : Nat → BitVec 64 × Nat} {R : MachineState → Prop} {l1 l2 hold : List (BitVec 64 × Nat)} {pv : VecHdr} {sp : Sponge} {bytes : List UInt8} {L : List (Nat × Nat)} {t : Nat}

local notation "Path'" => Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 Reg64.rdx) g.ps
local notation "Home'" => Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0

set_option maxHeartbeats 2000000 in
/-- **From the end of the loop over the tasks to the next turn**, or to the moves of the messages. The state was read at `m`. -/
theorem end_tree (H : Home') (hp : Placed productsCode k) (hop : ∀ b ∈ openBlocks g.ps.heap, b ∈ σ.live) (hfree : FreeSpec rt Sr) (hSr : Sr + 3184 ≤ S) (ht : t < 3) {m : MachineData} {b : TreeBufs} {s s' : Layer} {u : Array E} {c : E} {q : BitVec 64} {V1 V2 : Buf} {i rows : Nat} {f : Msg}
    {rst : List (BitVec 64 × Nat)} (A : TreeStateAt m.dmem (gf m0 (tr t)) b s u (i + 1)) (hg : s.groups = #[]) (hA : Ag m.dmem st.data.dmem (gf m0 (tr t + 24)) 48) (hl : s.logicalRows < 1024) (hr0 : 0 < rows) (hr1 : rows < 1024)
    (hlr : s'.logicalRows = s.logicalRows / 2) (hgr : s'.groups = s.groups) (hones : s'.ones = coarsen s.ones 1) (hR : Rep s'.values (coarsen s.ones 1) (s.logicalRows / 2) ∧ fullT s'.values (s.logicalRows / 2) = foldStride 2 c (fullT s.values s.logicalRows))
    (hval : s'.values.toList = rowsTo s.values c rows) (P : Path' L hold h0 lines (depth m0) l1 (V2.block 16 ++ (V1.block 16 ++ ((q, 96 * rows) :: ((oldV b).block 24 ++ ((oldO b).block 16 ++ rst))))) σ' pv sp bytes st.data)
    (w0 : FW m0 st.data (tr t) b.vcap) (w1 : FW m0 st.data (tr t + 8) b.vp.toNat) (w72 : FW m0 st.data (tr t + 72) b.ocap) (w80 : FW m0 st.data (tr t + 80) b.op.toNat) (w96 : FW m0 st.data (tr t + 96) s.logicalRows) (E : EndW m0 t rows st.data)
    (hV1 : V1.At st.data.dmem (gf m0 2128) (coarsen s.ones 1).length) (hra : RangesAt st.data.dmem V1.ptr (coarsen s.ones 1)) {n2 : Nat} (hV2 : V2.At st.data.dmem (gf m0 1344) n2) (hqa : q ≠ 0 ∧ q.toNat % 8 = 0) (hes : EsAt st.data.dmem q (rowsTo s.values c rows))
    (G : Gath m0 st.data f) (h14 : reg st.data .r14 = q) (h15 : reg st.data .r15 = BitVec.ofNat 64 t) (hpc : st.pc = Host.addrOf (k + 7028)) (hs : Reaches s0 st)
    (cont : ∀ st' σ'', st'.pc = Host.addrOf (k + if t = 2 then 7336 else 6371) → Path' (wr t) (l1 ++ (V1.block 16 ++ ((q, 96 * rows) :: rst))) st.data lines (depth m0) l1 (V1.block 16 ++ ((q, 96 * rows) :: rst)) σ'' pv sp bytes st'.data →
      TreeStateAt st'.data.dmem (gf m0 (tr t)) (foldBufs b q (4 * rows) V1) s' (foldStride 2 c u) i → reg st'.data .r14 = gf m0 (656 + 8 * t) → reg st'.data .r15 = BitVec.ofNat 64 (t + 1) → MsgAt st'.data.dmem (gf m0 (672 + 96 * t)) f → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have htr : tr t + 104 ≤ 3072 := by unfold tr; omega
  have nat : ∀ {x : Nat}, x < 2 ^ 64 → (BitVec.ofNat 64 x).toNat = x := fun h ↦ ofNat_word h
  obtain ⟨cw, c72, c0, c96, cm, cg, cl⟩ := end_clear t ht
  have hnl : (coarsen s.ones 1).length < 2 ^ 64 := by have := hV1.le; have := hV1.small; omega
  have hVs := hV1.small
  have wd : ∀ {m : MachineData} {V : Buf} {n o : Nat}, V.At m.dmem (gf m0 o) n → FW m0 m o V.cap ∧ FW m0 m (o + 8) V.ptr.toNat ∧ FW m0 m (o + 16) n := fun {m V n o} h ↦ by
    have h1 := ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt h.ptr
    have h2 := ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt h.len
    rw [off, ← gf_add] at h1 h2
    exact ⟨ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt h.cap, h1, h2⟩
  obtain ⟨v0, v1, v2⟩ := wd hV1
  obtain ⟨p0, p1, -⟩ := wd hV2
  have ins : ∀ x ∈ V1.block 16 ++ ((q, 96 * rows) :: rst), x ∈ V1.block 16 ++ ((q, 96 * rows) :: ((oldO b).block 16 ++ rst)) := fun x hx ↦
    (List.mem_append.mp hx).elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ ((List.mem_cons.mp h).elim (fun e ↦ e ▸ List.mem_cons_self) fun h ↦ List.mem_cons_of_mem _ (List.mem_append_right _ h))
  have sub1 : ∀ x ∈ l1 ++ (V1.block 16 ++ ((q, 96 * rows) :: rst)), x ∈ l1 ++ (V2.block 16 ++ (V1.block 16 ++ ((q, 96 * rows) :: ((oldO b).block 16 ++ rst)))) := fun x hx ↦
    (List.mem_append.mp hx).elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ (List.mem_append_right _ (ins x h))
  have sub2 : ∀ x ∈ l1 ++ (V1.block 16 ++ ((q, 96 * rows) :: rst)), x ∈ l1 ++ (V2.block 16 ++ (V1.block 16 ++ ((q, 96 * rows) :: rst))) := fun x hx ↦
    (List.mem_append.mp hx).elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ (List.mem_append_right _ h)
  have P' := P.perm (perm1 ((oldV b).block 24) ((oldO b).block 16) (V1.block 16) (V2.block 16) (q, 96 * rows) rst)
  have P0 : Path' (wr t) (l1 ++ (V1.block 16 ++ ((q, 96 * rows) :: rst))) st.data lines (depth m0) l1 _ σ' pv sp bytes st.data := Path.start P'.kept P'.tr fun x hx ↦
    (List.mem_append.mp (sub1 x hx)).elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ (List.mem_append_right _ h)
  have ptrF : ∀ {i ret o' : Nat} {xs : List (Reg64 × Sym)} {fs : List (Nat × Sym)} {vs : List (BitVec 64)} {st' : MachineState} (o : Nat), (at0 o).eval ((atFree i ret o' xs fs).envAt k (ghosts m0 (gotAddr "free" :: vs)) st'.data) = gf m0 o :=
    fun {i ret o' xs fs vs st'} o ↦ frame_ptr (k := k) (st := st') (A := atFree i ret o' xs fs) (rs := [(gotAddr "free", 8)]) H rfl o
  -- The old values are freed.
  refine free_at H hp hfree hSr hop (free_ok t ht).1 (keep_saved t ht).1 (b := oldV b) (a := 0) P0 sub1 w0 w1 (fun _ h ↦ by cases h) (fun x hx ↦ ?_) hpc hs fun st1 σ1 hpc1 P1 f1 _ r1 hs1 ↦ ?_
  · rw [List.mem_singleton.mp hx, ptrF]; exact E.w48
  have y1 : ∀ {o v : Nat}, o + 8 ≤ 3072 → FW m0 st.data o v → FW m0 st1.data o v := fun h1 h2 ↦ f1.word rfl h1 h2
  let vs1 : List (BitVec 64) := [0, 0, q, BitVec.ofNat 64 (4 * rows), BitVec.ofNat 64 s.logicalRows, BitVec.ofNat 64 V1.cap, V1.ptr, BitVec.ofNat 64 (coarsen s.ones 1).length]
  have hrs1 : (atStore t).regions (ghosts m0 vs1) = frameReg m0 :: [] := rfl
  have bx1 : reg st1.data .rbx = gf m0 (tr t) := r1.1.trans (ptrF _)
  refine P1.walk H (psIn g m0) hp (store_ok t ht) (bs := [(1472, 16)]) ⟨rfl, rfl, rfl, rfl, by decide⟩ hrs1 (fun _ h ↦ by cases h) .nil hpc1 ⟨bx1.trans (frame_ptr H hrs1 _).symm, r1.2.1.trans h14, trivial⟩
    (fs := [(336, .var 21), (tr t + 96, .var 22), (2128, .var 23), (2136, .var 24), (2144, .var 25)]) (ms := [])
    ⟨by show FW _ _ _ (BitVec.ofNat 64 _).toNat; rw [nat (by omega)]; exact y1 (by decide) E.w336, by show FW _ _ _ (BitVec.ofNat 64 _).toNat; rw [nat (by omega)]; exact y1 (by omega) w96, by show FW _ _ _ (BitVec.ofNat 64 _).toNat; rw [nat (by omega)]; exact y1 (by decide) v0,
      y1 (by decide) v1, by show FW _ _ _ (BitVec.ofNat 64 _).toNat; rw [nat hnl]; exact y1 (by decide) v2, trivial⟩ trivial trivial trivial (c := (0, 0)) (.inl rfl) (fun w hw p hp' ↦ by rw [List.mem_singleton.mp hw] at hp'; cases hp') hs1 ⟨fun st2 G2 hs2 hlv ↦ ?_, trivial⟩
  obtain ⟨P2, -⟩ := hlv rfl
  obtain ⟨-, f2, -, r2, x2, -⟩ := G2.live rfl
  have f2 : FrSame m0 [(1472, 1496), (tr t, tr t + 24), (tr t + 96, tr t + 104)] st1.data.dmem st2.data.dmem := f2
  have y2 : ∀ {o v : Nat}, o ∈ [464, 1344, 1352, 1440] ++ accOff → FW m0 st.data o v → FW m0 st2.data o v := fun h1 h2 ↦ f2.word (cl _ h1).1 (cl _ h1).2.2 (y1 (cl _ h1).2.2 h2)
  have a72 : Ag st1.data.dmem st2.data.dmem (gf m0 (tr t + 72)) 24 := f2.ag c72 (by omega)
  have o72 : FW m0 st2.data (tr t + 72) b.ocap := Ag.word (y1 (by omega) w72) (a72.head (by omega))
  have o80 : FW m0 st2.data (tr t + 72 + 8) b.op.toNat := by
    have a := a72.part (o := 8) (k := 8) (by omega)
    rw [off, ← gf_add] at a
    exact Ag.word (y1 (by omega) w80) a
  have z96 : FW m0 st2.data (tr t + 96) (s.logicalRows / 2) := by
    have h := x2.2.2.2.1
    have e : (Sym.bin .shr .W64 (.var 22) (.lit 1)).eval ((atStore t).envAt k (ghosts m0 vs1) st1.data) = BitVec.ofNat 64 (s.logicalRows / 2) := half_num _ hl
    exact word_nat (by omega) (e ▸ h)
  -- The old runs are freed.
  have P2' := P2.perm (l2' := (oldO b).block 16 ++ (V2.block 16 ++ (V1.block 16 ++ ((q, 96 * rows) :: rst)))) (by
    rw [List.perm_iff_count]; intro a; simp only [List.count_append, List.count_cons]; omega)
  refine free_at H hp hfree hSr hop (free_ok t ht).2 (keep_saved t ht).2 (b := oldO b) (a := 0) P2' sub2 o72 o80 (fun x hx ↦ ?_) (fun _ h ↦ by cases h) (G2.stop _ rfl) hs2 fun st3 σ3 hpc3 P3 f3 _ r3 hs3 ↦ ?_
  · rw [List.mem_singleton.mp hx, ptrF]; exact r2.1.trans (frame_ptr H hrs1 _)
  have y3 : ∀ {o v : Nat}, o + 8 ≤ 3072 → FW m0 st2.data o v → FW m0 st3.data o v := fun h1 h2 ↦ f3.word rfl h1 h2
  let vs3 : List (BitVec 64) := [0, 0, BitVec.ofNat 64 V1.cap, V1.ptr, BitVec.ofNat 64 (coarsen s.ones 1).length]
  have hrs3 : (atOnes t).regions (ghosts m0 vs3) = frameReg m0 :: [] := rfl
  refine P3.walk H (psIn g m0) hp (ones_ok t ht) (bs := [(1472, 16)]) ⟨rfl, rfl, rfl, rfl, by decide⟩ hrs3 (fun _ h ↦ by cases h) .nil hpc3 trivial (fs := [(1472, .var 20), (1480, .var 21), (1488, .var 22), (464, at0 (tr t + 72))]) (ms := [])
    ⟨y3 (by decide) x2.2.2.2.2.1, y3 (by decide) x2.2.2.2.2.2.1, y3 (by decide) x2.2.2.2.2.2.2.1, by show FW _ _ _ ((at0 (tr t + 72)).eval _).toNat; rw [show (at0 (tr t + 72)).eval _ = gf m0 (tr t + 72) from frame_ptr H hrs3 _]; exact y3 (o := 464) (by decide) (y2 (by decide) E.w464), trivial⟩
    trivial trivial trivial (c := (0, 0)) (.inl rfl) (fun w hw p hp' ↦ by rw [List.mem_singleton.mp hw] at hp'; cases hp') hs3 ⟨fun st4 G4 hs4 hlv ↦ ?_, trivial⟩
  obtain ⟨P4, -⟩ := hlv rfl
  obtain ⟨-, f4, -, r4, x4, -⟩ := G4.live rfl
  have f4 : FrSame m0 [(tr t + 72, tr t + 96)] st3.data.dmem st4.data.dmem := f4
  have y4 : ∀ {o v : Nat}, o ∈ [464, 1344, 1352, 1440] ++ accOff → FW m0 st.data o v → FW m0 st4.data o v := fun h1 h2 ↦ f4.word (cl _ h1).2.1 (cl _ h1).2.2 (y3 (cl _ h1).2.2 (y2 h1 h2))
  -- The pairs' runs are freed.
  refine free_at H hp hfree hSr hop free3_ok (by decide) (b := V2) (a := gf m0 (656 + 8 * t)) P4 (fun _ h ↦ h) (y4 (by decide) p0) (y4 (by decide) p1) (fun _ h ↦ by cases h) (fun x hx ↦ ?_) (G4.stop _ rfl) hs4 fun st5 σ5 hpc5 P5 f5 _ r5 hs5 ↦ ?_
  · rw [List.mem_singleton.mp hx]; exact y4 (by decide) E.w1440
  have y5 : ∀ {o v : Nat}, o + 8 ≤ 3072 → FW m0 st4.data o v → FW m0 st5.data o v := fun h1 h2 ↦ f5.word rfl h1 h2
  have e15 : reg st5.data .r15 = BitVec.ofNat 64 t := r5.2.1.trans (r4.1.trans (r3.2.1.trans (r2.2.1.trans (r1.2.2.1.trans h15))))
  let vs5 : List (BitVec 64) := [0, 0] ++ (List.range 12).map (msgW f)
  have gh : ∀ j < 12, ghosts m0 vs5 (20 + j) = msgW f j := fun j hj ↦ by interval_cases j <;> rfl
  have hrs5 : (atNext t).regions (ghosts m0 vs5) = frameReg m0 :: [] := rfl
  refine P5.walk H (psIn g m0) hp (next_ok t ht) (bs := [(128, 32), (160, 32), (224, 32)]) ⟨rfl, (List.append_nil _).symm, rfl, rfl, by decide⟩ hrs5 (fun _ h ↦ by cases h) .nil hpc5 ⟨e15, trivial⟩ (fs := (List.range 12).map fun j ↦ (accOff.getD j 0, Sym.var (20 + j))) (ms := [])
    (allOf_intro fun x hx ↦ ?_) trivial trivial trivial (c := (0, 0)) (.inl rfl) (fun w hw p hp' ↦ by rw [List.mem_singleton.mp hw] at hp'; cases hp') hs5 ⟨fun st6 G6 hs6 hlv ↦ ?_, trivial⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    have hj := List.mem_range.mp hj
    show FW m0 st5.data _ (ghosts m0 vs5 (20 + j)).toNat
    rw [gh j hj]
    have hm : accOff.getD j 0 ∈ [464, 1344, 1352, 1440] ++ accOff := (by decide : ∀ j < 12, accOff.getD j 0 ∈ [464, 1344, 1352, 1440] ++ accOff) j hj
    exact y5 (cl _ hm).2.2 (y4 hm (G j hj))
  obtain ⟨P6, -⟩ := hlv rfl
  obtain ⟨-, f6, -, r6, x6, -⟩ := G6.live rfl
  have f6 : FrSame m0 [(672 + 96 * t, 672 + 96 * t + 96)] st5.data.dmem st6.data.dmem := f6
  have a6 : ∀ {o v : Nat}, o + 8 ≤ 104 → FW m0 st5.data (tr t + o) v → FW m0 st6.data (tr t + o) v := fun {o v} ho h ↦ by
    have := (f6.ag cm htr).part (o := o) (k := 8) (by omega)
    rw [off, ← gf_add] at this
    exact Ag.word h this
  have a4 : ∀ {o v : Nat}, o + 8 ≤ 24 → FW m0 st2.data (tr t + o) v → FW m0 st6.data (tr t + o) v := fun {o v} ho h ↦ by
    have := (f4.ag c0 (by omega)).part (o := o) (k := 8) (by omega)
    rw [off, ← gf_add] at this
    exact a6 (by omega) (y5 (by omega) (Ag.word (y3 (by omega) h) this))
  have hvl : (rowsTo s.values c rows).length = 4 * rows := rowsTo_length _ _ _
  have mq : (q, 96 * rows) ∈ l1 ++ (V1.block 16 ++ ((q, 96 * rows) :: rst)) := List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)
  have es6 : EsAt st6.data.dmem q s'.values.toList := by
    rw [hval]
    refine Ag.es hes fun i hi ↦ ?_
    rw [hvl] at hi
    exact P6.own _ mq _ (inRange_lt' (by simp only; omega))
  refine cont st6 σ5 (G6.stop _ rfl) P6 (fold_state A hg hlr hgr hones hR ⟨by rw [← Array.length_toList, hval, hvl], by omega, by omega⟩ hqa ⟨hV1.ne, hV1.aligned, hVs, hV1.le⟩ (a4 (o := 0) (by decide) (word_nat (by omega) x2.1)) (a4 (by decide) x2.2.1) (a4 (by decide) (word_nat (by omega) x2.2.2.1))
    (a6 (by decide) (y5 (by omega) (word_nat (by omega) x4.1))) (a6 (by decide) (y5 (by omega) x4.2.1)) (a6 (by decide) (y5 (by omega) (word_nat hnl x4.2.2.1))) (a6 (by decide) (y5 (by omega) (f4.word c96 (by omega) (y3 (by omega) z96))))
    (fun i hi ↦ (P6.frame.ag cg (by omega) i hi).trans (hA i hi)) es6 (Ag.ranges hra (Buf.ag (b := V1) (z := 16) (P6.own.sub fun x hx ↦ List.mem_append_right _ (List.mem_append_left _ hx)) (fun _ h ↦ h) hV1.le)))
    (r6.1.trans r5.1) r6.2.1 (msg_at H (by omega) fun j hj ↦ ?_) hs6
  have h := mem_of_allOf x6 (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
  have h' : FW m0 st6.data (672 + 96 * t + 8 * j) (ghosts m0 vs5 (20 + j)).toNat := h
  rwa [gh j hj] at h'

end

#guard_axioms end_tree

end ProverAsm.Bus.X64.Products.Round.Scal
