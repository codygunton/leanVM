module

public import ProverAsm.Bus.X64.Products.Round.ScalLoop
import ProverAsm.Bus.X64.Products.Halve.Walks
import ProverAsm.Bus.X64.Products.Halve.Run
import all ProverAsm.Bus.X64.Products.Halve.Run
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
# The fold of a tree below 1024 rows: up to the loop over the tasks (6371 to 6686)

`begin_tree`: the challenge is copied, the block for the folded rows is taken, and the runs of ones are halved twice. Its one other end is a refused allocation.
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


open ProverAsm.Bus.X64.Products.Two (zeroC refused_at usize_fw word_nat runs_few zero_eval)
open ProverAsm.Bus.X64.Products.Begin (ofNat_word add64)
open ProverAsm.Bus.X64.Products.Halve (hv)

set_option Elab.async false

/-- The number of the folded rows of a tree with `s` rows stored. -/
theorem rows_num : ∀ s < 1024, BinOp.apply .add .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 (4 * s)) (BitVec.ofNat 64 3)) (if CmpOp.bit.apply .W32 (BitVec.ofNat 64 (4 * s)) (BitVec.ofNat 64 2) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = BitVec.ofNat 64 ((s + 1) / 2) := by
  decide +kernel

/-- The bytes of `r` rows, and the number of their scalars. -/
theorem bytes_num : ∀ r < 1024, BinOp.apply .add .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 r) (BitVec.ofNat 64 5)) (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 r) (BitVec.ofNat 64 5)) (BitVec.ofNat 64 2)) = BitVec.ofNat 64 (96 * r) ∧
    BinOp.apply .mul .W64 (BitVec.ofNat 64 r) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (4 * r) := by decide +kernel

/-- The number of the pairs of `r` rows, and that of the tasks. -/
theorem pairs_num : ∀ r < 1024, let p := BinOp.apply .sub .W64 (BitVec.ofNat 64 r) (BinOp.apply .shr .W64 (BitVec.ofNat 64 r) (BitVec.ofNat 64 1))
    p = BitVec.ofNat 64 ((r + 1) / 2) ∧ BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (BinOp.apply .shr .W64 p (BitVec.ofNat 64 4)) (BitVec.ofNat 64 18446744073709551615))
      (if CmpOp.ult.apply .W64 (BinOp.apply .and .W32 p (BitVec.ofNat 64 15)) (BitVec.ofNat 64 1) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = BitVec.ofNat 64 (((r + 1) / 2 + 15) / 16) ∧
    (CmpOp.ult.apply .W64 (BitVec.ofNat 64 r) (BitVec.ofNat 64 2047) || CmpOp.eq.apply .W64 (BitVec.ofNat 64 r) (BitVec.ofNat 64 2047)) = true := by decide +kernel

/-- What the stretch writes leaves the state of the tree and the weights, and the halving the words that are read later. -/
theorem wrF_state : ∀ t < 3, clear wrF (tr t) 104 = true := by decide
theorem wrF_weights : clear wrF 1728 80 = true := by decide
theorem halve_wr : within (hv 1).wr wrF = true ∧ within (hv 2).wr wrF = true ∧ (∀ o ∈ [40, 48, 56, 336, 464, 1440, 1680, 1688, 1696, 2128, 2136, 2144, 2616], clear (hv 1).wr o 8 = true ∧ clear (hv 2).wr o 8 = true) := by decide

public section

/-- **The words that the end of the turn reads**: the state's address, the number of the folded scalars, the addresses of the runs' `Vec` and of the next state's word. -/
structure EndW (m0 : MachineData) (t rows : Nat) (m : MachineData) : Prop where
  w48 : FW m0 m 48 (gf m0 (tr t)).toNat
  w336 : FW m0 m 336 (4 * rows)
  w464 : FW m0 m 464 (gf m0 (tr t + 72)).toNat
  w1440 : FW m0 m 1440 (gf m0 (656 + 8 * t)).toNat

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 h0 : MachineData} {k : Nat} {s0 st : MachineState}
  {lines : Nat → BitVec 64 × Nat} {R : MachineState → Prop} {l1 l2 hold : List (BitVec 64 × Nat)} {pv : VecHdr} {sp : Sponge} {bytes : List UInt8} {L : List (Nat × Nat)} {t : Nat}

local notation "Path'" => Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 Reg64.rdx) g.ps
local notation "Home'" => Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0

set_option maxHeartbeats 2000000 in
/-- **From the head of the turn to the loop over the tasks.** -/
theorem begin_tree (H : Home') (hp : Placed productsCode k) (hop : ∀ b ∈ openBlocks g.ps.heap, b ∈ σ.live) (hal : RustAllocSpec rt Sr) (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hre' : RustReallocSpec rt Sr) (hSr : Sr + 3184 ≤ S) (ht : t < 3)
    {b : TreeBufs} {s : Layer} {u : Array E} {c : E} {i : Nat} {W : EqBufs} {eq : SplitEq} (P : Path' wrF (l1 ++ l2) st.data lines (depth m0) l1 l2 σ' pv sp bytes st.data) (A : TreeStateAt st.data.dmem (gf m0 (tr t)) b s u i) (hg : s.groups = #[]) (hi : 2 ^ i < 1024)
    (hbv : ∀ x ∈ (Buf.mk b.vp b.vcap).block 24, x ∈ l1 ++ l2) (hbo : ∀ x ∈ (Buf.mk b.op b.ocap).block 16, x ∈ l1 ++ l2) (hW : WeightsAt st.data.dmem (gf m0 1728) W eq) (hWb : ∀ x ∈ W.blocks, x ∈ l1 ++ l2) (hc : EsAt st.data.dmem (gf m0 2256) [c])
    (h13 : reg st.data .r13 = BitVec.ofNat 64 (2 ^ 59)) (h14 : reg st.data .r14 = gf m0 (648 + 8 * t)) (h15 : reg st.data .r15 = BitVec.ofNat 64 t) (w648 : FW m0 st.data (648 + 8 * t) (gf m0 (tr t)).toNat) (hpc : st.pc = Host.addrOf (k + 6371)) (hs : Reaches s0 st)
    (stop : ∀ st', ProductsRefused k s0 st' → R st') {rows pairs : Nat} (hrows : rows = (s.values.size / 4 + 1) / 2) (hpairs : pairs = (rows + 1) / 2)
    (cont : ∀ st' σ'' (q : BitVec 64) (V1 V2 : Buf), st'.pc = Host.addrOf (k + 6686) → Path' wrF (l1 ++ l2) st.data lines (depth m0) l1 (V2.block 16 ++ (V1.block 16 ++ ((q, 96 * rows) :: l2))) σ'' pv sp bytes st'.data → (q, 96 * rows) ∉ ((l1 ++ l2) ++ V1.block 16) ++ V2.block 16 →
      FamsIn m0 t W eq ⟨b.vp, b.vcap⟩ s.values V1 (coarsen s.ones 1) V2 (coarsen (coarsen s.ones 1) 1) c q rows pairs (((l1 ++ l2) ++ V1.block 16) ++ V2.block 16) st'.data → EndW m0 t rows st'.data →
      reg st'.data .rbx = BitVec.ofNat 64 0 → reg st'.data .r12 = BitVec.ofNat 64 ((pairs + 15) / 16) → reg st'.data .r14 = q → reg st'.data .r15 = BitVec.ofNat 64 t → (∀ j < 12, FW m0 st'.data (accOff.getD j 0) 0) → q ≠ 0 ∧ q.toNat % 8 = 0 → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hi9 : i ≤ 9 := by
    by_contra hx
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show 10 ≤ i by omega)
    omega
  have St := Two.stored_of A (by omega) hg
  have hrw := ProverAsm.Model.Gkr.rows_of_groups s hg
  have h4s := A.stored
  have hrep := A.ok.rep
  rw [hrw] at h4s hrep
  have hlog := A.ok.rows
  have hsz : s.values.size = 4 * (s.values.size / 4) := by have := hrep.1; omega
  have hsb : s.values.size / 4 < 1024 := by have := hrep.2.1; omega
  have hR0 : 0 < rows := by omega
  have hR1 : rows < 1024 := by omega
  have htr : tr t + 104 ≤ 3072 := by unfold tr; omega
  have nat : ∀ {x : Nat}, x < 2 ^ 64 → (BitVec.ofNat 64 x).toNat = x := fun h ↦ ofNat_word h
  have w : ∀ {o v : Nat}, UsizeAt st.data.dmem (off (gf m0 (tr t)) o) v → FW m0 st.data (tr t + o) v := fun h ↦ by
    have := ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt h
    rwa [off, ← gf_add] at this
  have V0 := A.layer.1.1
  obtain ⟨⟨⟨cp, -, hvp, hvn, -⟩, -⟩, -, -, ⟨q', ⟨c', -, -, hon, -⟩, -⟩, -⟩ := A.layer
  obtain ⟨-, -, -, -, -, -, b6⟩ := A.bufs
  rw [Array.length_toList] at hvn V0
  have w2 := w hvn
  have w80 := w b6
  have w88 : FW m0 st.data (tr t + 88) s.ones.length := w (by rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add] at hon; exact hon)
  have hends : ∀ r ∈ s.ones, r.2 ≤ 1024 := fun r hr ↦ by have := A.ends r hr; omega
  have hfew := runs_few A.ok.sorted hends
  have hends' : ∀ r ∈ coarsen s.ones 1, r.2 ≤ 1024 := fun r hr ↦ by
    obtain ⟨-, r0, h1, -, h2⟩ := ProverAsm.Model.Gkr.mem_coarsen hr
    have := hends r0 h1
    omega
  have hso' := ProverAsm.Model.Gkr.sorted_coarsen A.ok.sorted 1
  have hfew' := runs_few hso' hends'
  generalize hH : l1 ++ l2 = hold at P hbv hbo hWb cont
  have cs := wrF_state t ht
  -- A word of the state while only `wrF` is written.
  have stw : ∀ {m : MachineData} {o v : Nat}, FrSame m0 wrF st.data.dmem m.dmem → o + 8 ≤ 104 → FW m0 st.data (tr t + o) v → FW m0 m (tr t + o) v := fun {m o v} hf ho hw ↦ by
    have := (hf.ag cs htr).part (o := o) (k := 8) (by omega)
    rw [off, ← gf_add] at this
    exact Ag.word hw this
  -- The block for the folded rows.
  let vs : List (BitVec 64) := [0, 0, BitVec.ofNat 64 s.values.size, lwk 0 c, lwk 1 c, lwk 2 c]
  have hrs : (atHead t).regions (ghosts m0 vs) = frameReg m0 :: [] := rfl
  have ptr1 : ∀ o, (at0 o).eval ((atHead t).envAt k (ghosts m0 vs) st.data) = gf m0 o := fun o ↦ frame_ptr H hrs o
  have eR : rowsS.eval ((atHead t).envAt k (ghosts m0 vs) st.data) = BitVec.ofNat 64 rows := by
    have h1 := rows_num _ hsb
    rw [← hsz, ← hrows] at h1
    exact h1
  have eB : (bytesS rowsS).eval ((atHead t).envAt k (ghosts m0 vs) st.data) = BitVec.ofNat 64 (96 * rows) := by
    show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (rowsS.eval _) _) (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (rowsS.eval _) _) _) = _
    rw [eR]
    exact (bytes_num rows hR1).1
  refine P.walk H (psIn g m0) hp (head_ok t ht) (bs := [(2256, 16), (1680, 16)]) ⟨rfl, rfl, rfl, rfl, by decide⟩ hrs (fun _ h ↦ by cases h) .nil hpc ⟨h14.trans (ptr1 _).symm, h15, trivial⟩
    (fs := [(648 + 8 * t, at0 (tr t)), (tr t + 16, .var 20), (2256, .var 21), (2264, .var 22), (2272, .var 23)]) (ms := [])
    ⟨by show FW _ _ _ ((at0 (tr t)).eval _).toNat; rw [ptr1]; exact w648, by show FW _ _ _ (BitVec.ofNat 64 _).toNat; rw [nat (by omega)]; exact w2, es_frame hc (e := 0) (m := 0) Nat.one_pos (by decide), es_frame hc (e := 0) (m := 1) Nat.one_pos (by decide),
      es_frame hc (e := 0) (m := 2) Nat.one_pos (by decide), trivial⟩ trivial trivial trivial (c := (0, 0)) (.inl rfl) (fun w hw p hp' ↦ ?_) hs ⟨fun st1 G1 _ _ ↦ ?_, fun st1 G1 hs1 hlv ↦ ?_, trivial⟩
  · simp only [wHead, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> cases hp'
  · have h1 : CmpOp.eq.apply .W64 (rowsS.eval ((atHead t).envAt k (ghosts m0 vs) st.data)) (BitVec.ofNat 64 0) = true := G1.conds.1
    rw [eR, cmp_eq (by omega) (by decide) rfl] at h1
    have := of_decide_eq_true h1
    omega
  obtain ⟨P1, q1⟩ := hlv rfl
  obtain ⟨-, f1, -, r1, x1, -⟩ := G1.live rfl
  have hst1 := G1.stop _ rfl
  obtain ⟨r1di, r1si, r1bx, r112, r114, -⟩ := r1
  have x2616 : FW m0 st1.data 2616 (BitVec.ofNat 64 rows).toNat := eR ▸ x1.2.2.2.2.2.1
  refine Path.alloc H (psIn g m0) hal hSr hop P1 hst1.1 (n := 96 * rows) (by rw [r1di, eB]; exact nat (by omega)) (by rw [r1si]; rfl) (by omega) hs1 fun st2 σ2 l2' hcs P2 ha2 ↦ ?_
  have y2 : ∀ {o v : Nat}, o + 8 ≤ 3072 → v < 2 ^ 64 → FW m0 st1.data o (BitVec.ofNat 64 v).toNat → FW m0 st2.data o v := fun h1 h2 h3 ↦ ha2.frame.word rfl h1 (word_nat h2 h3)
  obtain ⟨x56, x128, x1680, x1688, x1696, -⟩ := x1
  have y56 : FW m0 st2.data 56 t := y2 (by decide) (by omega) x56
  have y128 : FW m0 st2.data 128 8 := y2 (by decide) (by decide) x128
  have y2616 : FW m0 st2.data 2616 rows := y2 (by decide) (by omega) x2616
  have y1680 : FW m0 st2.data 1680 (lwk 0 c).toNat := ha2.frame.word rfl (by decide) x1680
  have y1688 : FW m0 st2.data 1688 (lwk 1 c).toNat := ha2.frame.word rfl (by decide) x1688
  have y1696 : FW m0 st2.data 1696 (lwk 2 c).toNat := ha2.frame.word rfl (by decide) x1696
  rcases hcs with ⟨hx, rfl, why⟩ | ⟨hx, h8, rfl⟩
  · exact refused_at (c := st1) H hp ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ null_ok.1 null_ok.2 rfl (fs := [(128, .lit 8)]) ⟨y128, trivial⟩ rfl rfl rfl rfl (.head _) P2 (ha2.pc.trans hst1.2) hx why ha2.answered (by decide) hst1.2 alloc_called rfl stop
  generalize hq : reg st2.data .rax = q at hx h8 P2
  have hqn : (q, 96 * rows) ∉ hold := fun h ↦ by
    have nd := (List.nodup_cons.mp (List.perm_middle.nodup_iff.mp (own_nodup P2.kept))).1
    rw [← hH] at h
    exact nd ((List.mem_append.mp h).elim (fun h ↦ List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _))
  let vs2 : List (BitVec 64) := [0, 0, q, BitVec.ofNat 64 rows, b.op, BitVec.ofNat 64 s.ones.length]
  have hrs2 : (atBlock t).regions (ghosts m0 vs2) = frameReg m0 :: [] := rfl
  have ptr2 : ∀ o, (at0 o).eval ((atBlock t).envAt k (ghosts m0 vs2) st2.data) = gf m0 o := fun o ↦ frame_ptr H hrs2 o
  refine P2.walk H (psIn g m0) hp (block_ok t ht) (bs := []) ⟨rfl, rfl, rfl, rfl, rfl⟩ hrs2 (fun _ h ↦ by cases h) .nil (ha2.pc.trans hst1.2)
    ⟨hq, (ha2.regs .rbx rfl).trans (r1bx.trans eR), ((ha2.regs .r12 rfl).trans r112).trans ((ptr1 _).trans (ptr2 _).symm), ((ha2.regs .r14 rfl).trans r114).trans ((ptr1 _).trans (ptr2 _).symm), trivial⟩
    (fs := [(tr t + 80, .var 22), (tr t + 88, .var 23)]) (ms := []) ⟨stw P2.frame (by decide) w80, by show FW _ _ _ (BitVec.ofNat 64 _).toNat; rw [nat (by omega)]; exact stw P2.frame (by decide) w88, trivial⟩ trivial trivial trivial
    (c := (0, 0)) (.inl rfl) (fun w hw p hp' ↦ ?_) ha2.reach ⟨fun st3 G3 hs3 hlv ↦ ?_, fun st3 G3 _ _ ↦ ?_, trivial⟩
  · simp only [wBlock, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> cases hp'
  swap
  · have h1 : (!(zeroC (.var 20)).eval ((atBlock t).envAt k (ghosts m0 vs2) st2.data)) = false := G3.conds.1
    rw [Bool.not_eq_false', zero_eval] at h1
    exact absurd (of_decide_eq_true h1) hx
  obtain ⟨P3, q3⟩ := hlv rfl
  obtain ⟨-, f3, -, r3, x3, -⟩ := G3.live rfl
  have e16 : (Sym.bin .shl .W64 (.var 23) (.lit 4)).eval ((atBlock t).envAt k (ghosts m0 vs2) st2.data) = BitVec.ofNat 64 (16 * s.ones.length) := Two.shl4 _
  have z3 : ∀ {o v : Nat}, clear [(40, 56), (336, 344), (384, 392), (464, 472), (1440, 1448)] o 8 = true → o + 8 ≤ 3072 → FW m0 st2.data o v → FW m0 st3.data o v := fun h1 h2 h3 ↦ f3.word h1 h2 h3
  have Q1 : Halve.Src hold st3.data b.op b.ocap s.ones := ⟨Ag.ranges St.ones (Buf.ag (b := ⟨b.op, b.ocap⟩) (z := 16) P3.own hbo St.ocap), hbo, St.ocap, fun r hr ↦ by have := hends r hr; have := A.ok.sorted.2 r hr; omega, by omega⟩
  -- The runs are halved.
  refine Halve.first H hp hmal hre hre' hSr hop (t := 1) (by decide) Q1 (P3.r13.trans h13) (b := q) (L := (hv 1).wr) (by decide) stop (fun st4 σ4 V1 hpc4 P4 a4 l4 c4 X4 _ hs4 ↦ ?_) s.ones.length 0 (Nat.zero_add _) rfl st3 σ2 (G3.stop _ rfl)
    (Path.start P3.kept P3.tr P3.sub) (fun _ h ↦ by cases h) (r3.1.trans (BitVec.add_zero _).symm) (r3.2.1.trans e16) (r3.2.2.1.trans (by show BinOp.add.apply .W64 b.op _ = _; rw [e16, add64])) hs3
  have PP4 := P3.join P4 (fun _ h ↦ h) halve_wr.1
  have y4 : ∀ {o v : Nat}, o ∈ [40, 48, 56, 336, 464, 1440, 1680, 1688, 1696, 2128, 2136, 2144, 2616] → o + 8 ≤ 3072 → FW m0 st3.data o v → FW m0 st4.data o v := fun h1 h2 h3 ↦ P4.frame.word (halve_wr.2.2 _ h1).1 h2 h3
  have cap : ∀ {V : Buf} {l l' : List (BitVec 64 × Nat)} {σ'' : RtState} {m : MachineData}, KeptAt rt S σ T pool wp tb cell sc (depth m0) (taken g) (g.regions m0) m0 σ'' lines (l1 ++ pv.block 1 ++ (V.block 16 ++ l)) m → V.cap < 2 ^ 63 := fun {V l l' σ'' m} hk ↦ by
    by_cases h0 : V.cap = 0
    · omega
    · have := (own_live hk (b := (V.ptr, 16 * V.cap)) (List.mem_append_right _ (List.mem_append_left _ (by rw [Buf.block, ite_eq_right h0]; exact List.mem_singleton_self _)))).2.2.2.1
      simp only at this; omega
  have hV1 : V1.cap < 2 ^ 63 := cap (l' := []) PP4.kept
  have hn1 : (coarsen s.ones 1).length < 2 ^ 64 := by have := X4.le; omega
  -- The `Vec` goes to 2128.
  let vs4 : List (BitVec 64) := [0, 0, BitVec.ofNat 64 V1.cap, V1.ptr, BitVec.ofNat 64 (coarsen s.ones 1).length]
  have hrs4 : atRows.regions (ghosts m0 vs4) = frameReg m0 :: [] := rfl
  have sub4 : ∀ x ∈ hold ++ V1.block 16, x ∈ l1 ++ (V1.block 16 ++ ((q, 96 * rows) :: l2)) := fun x hx ↦ (List.mem_append.mp hx).elim (PP4.sub x) fun h ↦ List.mem_append_right _ (List.mem_append_left _ h)
  have P4s : Path' wrF (hold ++ V1.block 16) st4.data lines (depth m0) l1 _ σ4 pv sp bytes st4.data := Path.start PP4.kept PP4.tr sub4
  refine P4s.walk H (psIn g m0) hp rows_ok (bs := []) ⟨rfl, rfl, rfl, rfl, rfl⟩ hrs4 (fun _ h ↦ by cases h) .nil hpc4 ⟨c4, a4, l4, trivial⟩ (fs := []) (ms := []) trivial trivial trivial trivial (c := (0, 0)) (.inl rfl)
    (fun w hw p hp' ↦ by rw [List.mem_singleton.mp hw] at hp'; cases hp') hs4 ⟨fun st5 G5 hs5 hlv ↦ ?_, trivial⟩
  obtain ⟨P5, -⟩ := hlv rfl
  obtain ⟨-, f5, -, r5, x5, -⟩ := G5.live rfl
  have f5 : FrSame m0 [(2128, 2152)] st4.data.dmem st5.data.dmem := f5
  have e16' : (Sym.bin .shl .W64 (.var 22) (.lit 4)).eval (atRows.envAt k (ghosts m0 vs4) st4.data) = BitVec.ofNat 64 (16 * (coarsen s.ones 1).length) := Two.shl4 _
  have v1h : ∀ x ∈ V1.block 16, x ∈ hold ++ V1.block 16 := fun _ h ↦ List.mem_append_right _ h
  have Q2 : Halve.Src (hold ++ V1.block 16) st5.data V1.ptr V1.cap (coarsen s.ones 1) := ⟨Ag.ranges X4.ranges (Buf.ag (b := V1) (z := 16) P5.own v1h X4.le), v1h, X4.le, fun r hr ↦ by have := hends' r hr; have := hso'.2 r hr; omega, by omega⟩
  -- The halved runs are halved.
  refine Halve.first H hp hmal hre hre' hSr hop (t := 2) (by decide) Q2 (P5.r13.trans (PP4.r13.trans h13)) (b := q) (L := (hv 2).wr) (by decide) stop (fun st6 σ6 V2 hpc6 P6 a6 l6 c6 X6 _ hs6 ↦ ?_) (coarsen s.ones 1).length 0 (Nat.zero_add _) rfl st5 σ4 (G5.stop _ rfl)
    (Path.start P5.kept P5.tr P5.sub) (fun _ h ↦ by cases h) (r5.1.trans (BitVec.add_zero _).symm) (r5.2.1.trans e16') (r5.2.2.1.trans (by show BinOp.add.apply .W64 V1.ptr _ = _; rw [e16', add64])) hs5
  have PP6 := P5.join P6 (fun _ h ↦ h) halve_wr.2.1
  have hV2 : V2.cap < 2 ^ 63 := cap (l' := []) PP6.kept
  have hn2 : (coarsen (coarsen s.ones 1) 1).length < 2 ^ 64 := by have := X6.le; omega
  have y6 : ∀ {o v : Nat}, o ∈ [40, 48, 56, 336, 464, 1440, 1680, 1688, 1696, 2128, 2136, 2144, 2616] → o + 8 ≤ 3072 → FW m0 st5.data o v → FW m0 st6.data o v := fun h1 h2 h3 ↦ P6.frame.word (halve_wr.2.2 _ h1).2 h2 h3
  have y36 : ∀ {o v : Nat}, o ∈ [40, 48, 56, 336, 464, 1440, 1680, 1688, 1696, 2616] → o + 8 ≤ 3072 → FW m0 st3.data o v → FW m0 st6.data o v := fun {o v} h1 h2 h3 ↦ by
    have h4 : o ∈ [40, 48, 56, 336, 464, 1440, 1680, 1688, 1696, 2128, 2136, 2144, 2616] ∧ clear [(2128, 2152)] o 8 = true := by clear h2 h3; revert o; decide
    exact y6 h4.1 h2 (f5.word h4.2 h2 (y4 h4.1 h2 h3))
  have hS3 : ∀ {o v : Nat}, o ∈ [56, 1680, 1688, 1696, 2616] → o + 8 ≤ 3072 → FW m0 st2.data o v → FW m0 st6.data o v := fun {o v} h1 h2 h3 ↦ by
    have h4 : o ∈ [40, 48, 56, 336, 464, 1440, 1680, 1688, 1696, 2616] ∧ clear [(40, 56), (336, 344), (384, 392), (464, 472), (1440, 1448)] o 8 = true := by clear h2 h3; revert o; decide
    exact y36 h4.1 h2 (z3 h4.2 h2 h3)
  have u40 : FW m0 st6.data 40 q.toNat := y36 (by decide) (by decide) x3.1
  have u48 : FW m0 st6.data 48 (gf m0 (tr t)).toNat := y36 (by decide) (by decide) (ptr2 (tr t) ▸ x3.2.1)
  have u336 : FW m0 st6.data 336 (4 * rows) := y36 (by decide) (by decide) (word_nat (by omega) ((bytes_num rows hR1).2 ▸ x3.2.2.1))
  have u464 : FW m0 st6.data 464 (gf m0 (tr t + 72)).toNat := y36 (by decide) (by decide) (ptr2 (tr t + 72) ▸ x3.2.2.2.1)
  have u1440 : FW m0 st6.data 1440 (gf m0 (656 + 8 * t)).toNat := y36 (by decide) (by decide) (ptr2 (656 + 8 * t) ▸ x3.2.2.2.2.1)
  have u56 : FW m0 st6.data 56 t := hS3 (by decide) (by decide) y56
  have u2616 : FW m0 st6.data 2616 rows := hS3 (by decide) (by decide) y2616
  -- The environment of the tasks.
  let vs6 : List (BitVec 64) := [0, 0, BitVec.ofNat 64 V2.cap, V2.ptr, BitVec.ofNat 64 (coarsen (coarsen s.ones 1) 1).length, q, BitVec.ofNat 64 rows]
  have hrs6 : (atPairs t).regions (ghosts m0 vs6) = frameReg m0 :: [] := rfl
  have ptr6 : ∀ o, (at0 o).eval ((atPairs t).envAt k (ghosts m0 vs6) st6.data) = gf m0 o := fun o ↦ frame_ptr H hrs6 o
  have sub6 : ∀ x ∈ (hold ++ V1.block 16) ++ V2.block 16, x ∈ l1 ++ (V2.block 16 ++ (V1.block 16 ++ ((q, 96 * rows) :: l2))) := fun x hx ↦ (List.mem_append.mp hx).elim (PP6.sub x) fun h ↦ List.mem_append_right _ (List.mem_append_left _ h)
  have P6s : Path' wrF ((hold ++ V1.block 16) ++ V2.block 16) st6.data lines (depth m0) l1 _ σ6 pv sp bytes st6.data := Path.start PP6.kept PP6.tr sub6
  obtain ⟨en1, en2, en3⟩ := pairs_num rows hR1
  refine P6s.walk H (psIn g m0) hp (pairs_ok t ht) (bs := [(128, 32), (160, 32), (224, 32)]) ⟨rfl, rfl, rfl, rfl, by decide⟩ hrs6 (fun _ h ↦ by cases h) .nil hpc6 ⟨c6, a6, l6, trivial⟩
    (fs := [(40, .var 23), (2616, .var 24), (56, .lit t), (48, at0 (tr t))]) (ms := [])
    ⟨u40, by show FW _ _ _ (BitVec.ofNat 64 _).toNat; rw [nat (by omega)]; exact u2616, by show FW _ _ _ (BitVec.ofNat 64 _).toNat; rw [nat (by omega)]; exact u56, by show FW _ _ _ ((at0 (tr t)).eval _).toNat; rw [ptr6]; exact u48, trivial⟩ trivial trivial trivial
    (c := (0, 0)) (.inl rfl) (fun w hw p hp' ↦ ?_) hs6 ⟨fun st7 G7 _ _ ↦ ?_, fun st7 G7 hs7 hlv ↦ ?_, fun st7 G7 _ _ ↦ ?_, trivial⟩
  · simp only [wPairs, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> cases hp'
  · have h1 : (zeroC (.var 24)).eval ((atPairs t).envAt k (ghosts m0 vs6) st6.data) = true := G7.conds.1
    rw [zero_eval] at h1
    have h2 : BitVec.ofNat 64 rows = 0 := of_decide_eq_true h1
    have : rows = 0 := (nat (by omega)).symm.trans (congrArg BitVec.toNat h2)
    omega
  swap
  · have h1 : (CmpOp.ult.apply .W64 (BitVec.ofNat 64 rows) (BitVec.ofNat 64 2047) || CmpOp.eq.apply .W64 (BitVec.ofNat 64 rows) (BitVec.ofNat 64 2047)) = false := G7.conds.1
    rw [en3] at h1
    cases h1
  obtain ⟨P7, -⟩ := hlv rfl
  obtain ⟨-, f7, -, r7, x7, -⟩ := G7.live rfl
  have f7 : FrSame m0 [(128, 192), (224, 256), (992, 1056), (1216, 1280), (1344, 1368), (2448, 2456), (2936, 2944)] st6.data.dmem st7.data.dmem := f7
  have y7 : ∀ {o v : Nat}, o ∈ [48, 336, 464, 1440, 1680, 1688, 1696, 2128, 2136, 2144, 2616] → o + 8 ≤ 3072 → FW m0 st6.data o v → FW m0 st7.data o v := fun {o v} h1 h2 h3 ↦ f7.word (by clear h2 h3; revert o; decide) h2 h3
  have P5' := PP4.join (P5.less fun x hx ↦ List.mem_append_left _ hx) (fun _ h ↦ h) (by decide)
  have P6' := P5'.join ((P6.widen halve_wr.2.1).less fun x hx ↦ List.mem_append_left _ hx) (fun _ h ↦ h) (by decide)
  have PF := P6'.join (P7.less fun x hx ↦ List.mem_append_left _ (List.mem_append_left _ hx)) (fun _ h ↦ h) (by decide)
  have nq : (q, 96 * rows) ∉ (hold ++ V1.block 16) ++ V2.block 16 := fun h ↦ by
    have nd := (List.nodup_append.mp (own_nodup PP6.kept)).2.1
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact hqn h
      · exact (List.nodup_append.mp (List.nodup_append.mp nd).2.1).2.2 _ h _ List.mem_cons_self rfl
    · exact (List.nodup_append.mp nd).2.2 _ h _ (List.mem_append_right _ List.mem_cons_self) rfl
  have at_ : ∀ {V : Buf} {id : List (Nat × Nat)} {m : MachineData} {o : Nat}, FW m0 m o V.cap → FW m0 m (o + 8) V.ptr.toNat → FW m0 m (o + 16) id.length → V.cap < 2 ^ 63 → id.length ≤ V.cap → V.ptr ≠ 0 → V.ptr.toNat % 8 = 0 → V.At m.dmem (gf m0 o) id.length :=
    fun {V id m o} h1 h2 h3 h4 h5 h6 h7 ↦ ⟨by have := usize_fw (o := o) (i := 0) h1; rwa [off, BitVec.add_zero] at this, usize_fw h2, usize_fw h3, h5, h4, h6, h7⟩
  have own7 : OwnSame (hold ++ V1.block 16) st4.data.dmem st7.data.dmem := (P5.own.trans P6.own).trans (P7.own.sub fun x hx ↦ List.mem_append_left _ hx)
  have hce : EsAt st7.data.dmem (gf m0 1680) [c] := by
    refine esAt_of_words (gf_wrap H (show 1680 + 24 ≤ 3072 by decide)) fun e he j hj ↦ ?_
    obtain rfl : e = 0 := by simpa using he
    rw [← gf_add]
    interval_cases j
    exacts [y7 (by decide) (by decide) (hS3 (by decide) (by decide) y1680), y7 (by decide) (by decide) (hS3 (by decide) (by decide) y1688), y7 (by decide) (by decide) (hS3 (by decide) (by decide) y1696)]
  have hin : ∀ x ∈ hold, x ∈ (hold ++ V1.block 16) ++ V2.block 16 := fun x hx ↦ List.mem_append_left _ (List.mem_append_left _ hx)
  have v25 : ∀ {o v : Nat}, o ∈ [2128, 2136, 2144] → FW m0 st5.data o v → FW m0 st7.data o v := fun {o v} h1 h3 ↦ by
    have h4 : o + 8 ≤ 3072 ∧ o ∈ [48, 336, 464, 1440, 1680, 1688, 1696, 2128, 2136, 2144, 2616] ∧ o ∈ [40, 48, 56, 336, 464, 1440, 1680, 1688, 1696, 2128, 2136, 2144, 2616] := by clear h3; revert o; decide
    exact y7 h4.2.1 h4.1 (y6 h4.2.2 h4.1 h3)
  have acc := fun j (hj : j < 12) ↦ mem_of_allOf x7 (List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))
  have x7' := fun p hp' ↦ mem_of_allOf x7 (List.mem_append_right ((List.range 12).map fun i ↦ (accOff.getD i 0, Sym.lit 0)) (b := p) hp')
  have env7 : ∀ j < 8, FW m0 st7.data (1216 + 8 * j) (gf m0 ([2448, 2616, 2128, tr t, 1680, 1344, 1728, 2936].getD j 0)).toNat := fun j hj ↦ by
    have h1 : ((1216 + 8 * j, at0 ([2448, 2616, 2128, tr t, 1680, 1344, 1728, 2936].getD j 0)) : Nat × Sym) ∈ [(1344, .var 20), (1352, .var 21), (1360, .var 22), (2448, pairsS), (2936, .var 23), (1216, at0 2448), (1224, at0 2616), (1232, at0 2128), (1240, at0 (tr t)), (1248, at0 1680),
        (1256, at0 1344), (1264, at0 1728), (1272, at0 2936)] := by
      interval_cases j <;> simp
    have h2 := x7' _ h1
    rw [← ptr6]
    exact h2
  refine cont st7 σ6 q V1 V2 (G7.stop _ rfl) PF nq ⟨?_, ⟨Ag.es St.values (by rw [Array.length_toList]; exact Buf.ag (b := ⟨b.vp, b.vcap⟩) (z := 24) PF.own hbv St.vcap), St.vcap, fun x hx ↦ hin x (hbv x hx)⟩,
      ⟨at_ (v25 (by decide) (word_nat (by omega) x5.1)) (v25 (by decide) x5.2.1) (v25 (by decide) (word_nat hn1 x5.2.2.1)) hV1 X4.le X4.ne X4.aligned, Ag.ranges X4.ranges (Buf.ag (b := V1) (z := 16) own7 v1h X4.le), fun x hx ↦ List.mem_append_left _ (v1h x hx)⟩,
      ⟨at_ (word_nat (by omega) (x7' (1344, .var 20) (by simp))) (x7' (1352, .var 21) (by simp)) (word_nat hn2 (x7' (1360, .var 22) (by simp))) hV2 X6.le X6.ne X6.aligned, Ag.ranges X6.ranges (Buf.ag (b := V2) (z := 16) P7.own (fun x hx ↦ List.mem_append_right _ hx) X6.le),
        fun x hx ↦ List.mem_append_right _ hx⟩, hce, ⟨hW.keep (PF.frame.ag wrF_weights (by decide)) PF.own hWb, fun x hx ↦ hin x (hWb x hx)⟩, env7, ?_, y7 (by decide) (by decide) u2616, x7' (2936, .var 23) (by simp)⟩
    ⟨y7 (by decide) (by decide) u48, y7 (by decide) (by decide) u336, y7 (by decide) (by decide) u464, y7 (by decide) (by decide) u1440⟩ r7.1 (r7.2.1.trans ?_) r7.2.2.1 r7.2.2.2.1 (fun j hj ↦ acc j hj) ⟨hx, h8⟩ hs7
  · obtain ⟨cap, u0, u1, u2, u3⟩ := V0
    have a : Ag st.data.dmem st7.data.dmem (gf m0 (tr t)) 24 := (PF.frame.ag cs htr).head (by omega)
    exact ⟨cap, Ag.usize u0 (a.head (by omega)), Ag.usize u1 (a.part (by omega)), Ag.usize u2 (a.part (by omega)), u3⟩
  · have h1 : FW m0 st7.data 2448 (pairsS.eval ((atPairs t).envAt k (ghosts m0 vs6) st6.data)).toNat := x7' (2448, pairsS) (by simp)
    rw [hpairs]
    exact word_nat (by omega) (en1 ▸ h1)
  · rw [hpairs]
    exact en2

end

#guard_axioms begin_tree

end ProverAsm.Bus.X64.Products.Round.Scal
