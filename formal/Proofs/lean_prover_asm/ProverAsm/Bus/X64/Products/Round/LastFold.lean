module

public import ProverAsm.Bus.X64.Products.Round.LastEnd
import ProverAsm.Bus.X64.Products.Round.LastWalks
public import ProverAsm.Bus.X64.Products.Halve.Cuts
import ProverAsm.Bus.X64.Products.Halve.Walks
import ProverAsm.Bus.X64.Products.Halve.Run
import all ProverAsm.Bus.X64.Products.Halve.Run
import ProverAsm.Bus.X64.Products.Kit.Kept
import ProverAsm.Bus.X64.Products.Kit.Stage
import ProverAsm.Bus.X64.Products.Kit.PathRo
import ProverAsm.Bus.X64.Products.Keep
import ProverAsm.Bus.X64.Products.Two.Pad
import all ProverAsm.Bus.X64.Products.Two.Pad
import ProverAsm.Bus.X64.Products.Two.Take
import all ProverAsm.Bus.X64.Products.Two.Take
import ProverAsm.Bus.X64.Products.Two.Room
import all ProverAsm.Bus.X64.Products.Two.Room
import ProverAsm.Bus.X64.Products.Two.Runs
import all ProverAsm.Bus.X64.Products.Two.Runs
import ProverAsm.Bus.X64.Products.Two.ScalFacts
import ProverAsm.Bus.X64.Products.Begin.Copy
import all ProverAsm.Bus.X64.Products.Begin.Copy
import ProverAsm.Bus.X64.LayoutTables.Pair.Facts
import ProverAsm.Bus.X64.LayoutTables.Clone.Tree
import ProverAsm.Heavy

/-!
# The last round's fold of a tree, whole (5495 to 5485 or 2689)

`fold_tree`: a tree without groups, of two rows, is folded into one. Its one other end is a refused allocation.
-/

namespace ProverAsm.Bus.X64.Products.Round.Last

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Statement.Transcript ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame
open ProverAsm.Bus.X64.Products.Two (stay_in eq_dec refused usize_fw word_nat shl4 zero_eval runs_few)
open ProverAsm.Bus.X64.Products.Begin (ofNat_word add64)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Model.Gkr (Sorted LayerState coarsen)
open ProverAsm.Bus.X64.Products.Halve (hv)
open ProverX64V3Clmul.Bus.GkrProveProductsWith (jumpTargets)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

public section

/-- What the halving writes, and the words that later steps read. -/
theorem halve_wr : within (Halve.hv 0).wr wrF = true ∧ (∀ o ∈ [56, 96, 128, 160, 224, 1440], clear (Halve.hv 0).wr o 8 = true) := by decide

theorem wr_sub : ∀ t < 3, clear wrF (tr t + 24) 48 = true := by decide

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 : MachineData} {k : Nat} {s0 st : MachineState}
  {lines : Nat → BitVec 64 × Nat} {R : MachineState → Prop} {l1 rst : List (BitVec 64 × Nat)} {pv : VecHdr} {sp : Sponge} {bytes : List UInt8} {t : Nat}

local notation "Path'" => Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 Reg64.rdx) g.ps
local notation "Home'" => Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0

set_option maxHeartbeats 2000000 in
/-- **A tree of two rows is folded**, from 5495. -/
theorem fold_tree (H : Home') (hp : Placed productsCode k) (hop : ∀ b ∈ openBlocks g.ps.heap, b ∈ σ.live) (Rt : RoAt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) m0 readOnly) (hT : TablesAt m0 S productsRodata)
    (hal : RustAllocSpec rt Sr) (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hre' : RustReallocSpec rt Sr) (hfree : FreeSpec rt Sr) (hfw : FoldWindowSpec rt Sr) (hSr : Sr + 3184 ≤ S) (ht : t < 3)
    {b : TreeBufs} {s : Layer} {u : Array E} {c : E} {N : Nat} (P : Path' wrF (l1 ++ ((oldV b).block 24 ++ ((oldO b).block 16 ++ rst))) st.data lines (depth m0) l1 ((oldV b).block 24 ++ ((oldO b).block 16 ++ rst)) σ' pv sp bytes st.data)
    (A : TreeStateAt st.data.dmem (gf m0 (tr t)) b s u 1) (hg : s.groups = #[]) (hbx : reg st.data .rbx = BitVec.ofNat 64 (104 * t)) (h14 : reg st.data .r14 = gf m0 (tr t)) (h13 : reg st.data .r13 = BitVec.ofNat 64 (2 ^ 59))
    (hc : EsAt st.data.dmem (gf m0 1216) [c]) (n0 : FW m0 st.data 2864 N) (n1 : FW m0 st.data 2880 N) (hpc : st.pc = Host.addrOf (k + 5495)) (hs : Reaches s0 st) (stop : ∀ st', ProductsRefused k s0 st' → R st')
    (cont : ∀ st' σ'' (q : BitVec 64) (V : Buf), st'.pc = Host.addrOf (k + if t = 2 then 2689 else 5485) → Path' (wr t) (l1 ++ rst) st.data lines (depth m0) l1 (V.block 16 ++ ((q, 96) :: rst)) σ'' pv sp bytes st'.data →
      TreeStateAt st'.data.dmem (gf m0 (tr t)) (foldBufs b q 4 V) (s.foldScalar 1 c) (foldStride 2 c u) 0 → (t < 2 → reg st'.data .rbx = BitVec.ofNat 64 (104 * (t + 1))) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hl, z, hz, hsz⟩ := last_size A.ok hg A.stored
  have hrows := ProverAsm.Model.Gkr.rows_of_groups s hg
  have St := Two.stored_of A (by decide) hg
  have htr : tr t + 104 ≤ 3072 := by unfold tr; omega
  have nat : ∀ {x : Nat}, x < 2 ^ 64 → (BitVec.ofNat 64 x).toNat = x := fun h ↦ ofNat_word h
  have w : ∀ {o v : Nat}, UsizeAt st.data.dmem (off (gf m0 (tr t)) o) v → FW m0 st.data (tr t + o) v := fun h ↦ by
    have := ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt h
    rwa [off, ← gf_add] at this
  have V0 := A.layer.1.1
  obtain ⟨⟨⟨cp, -, hvp, hvn, -⟩, -⟩, -, -, ⟨q', ⟨c', -, -, hon, -⟩, -⟩, hr⟩ := A.layer
  obtain ⟨b0, b1, -, -, -, -, b6⟩ := A.bufs
  rw [Array.length_toList] at hvn V0
  have w0 : FW m0 st.data (tr t) b.vcap := ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt b0
  have w1 := w b1
  have w2 := w hvn
  have w72 := w A.onesCap.1
  have w80 := w b6
  have w88 : FW m0 st.data (tr t + 88) s.ones.length := w (by rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add] at hon; exact hon)
  have w96 := w hr
  rw [hsz] at w2
  rw [hl] at w96
  have hends : ∀ r ∈ s.ones, r.2 ≤ 2 := fun r hr ↦ hl ▸ A.ends r hr
  have hfew := runs_few A.ok.sorted hends
  have hvh : ∀ x ∈ (oldV b).block 24, x ∈ l1 ++ ((oldV b).block 24 ++ ((oldO b).block 16 ++ rst)) := fun x hx ↦ List.mem_append_right _ (List.mem_append_left _ hx)
  have hoh : ∀ x ∈ (oldO b).block 16, x ∈ l1 ++ ((oldV b).block 24 ++ ((oldO b).block 16 ++ rst)) := fun x hx ↦ List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hx))
  have hrh : ∀ x ∈ l1 ++ rst, x ∈ l1 ++ ((oldV b).block 24 ++ ((oldO b).block 16 ++ rst)) := fun x hx ↦ (List.mem_append.mp hx).elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h))
  generalize hH : l1 ++ ((oldV b).block 24 ++ ((oldO b).block 16 ++ rst)) = hold at P hvh hoh hrh
  obtain ⟨cs, -, cw, -⟩ := wr_state t ht
  have cst := wr_sub t ht
  -- A word of the state while only `wrF` is written.
  have stw : ∀ {m : MachineData} {o v : Nat}, FrSame m0 wrF st.data.dmem m.dmem → o + 8 ≤ 104 → FW m0 st.data (tr t + o) v → FW m0 m (tr t + o) v := fun {m o v} hf ho hw ↦ by
    have := (hf.ag cs htr).part (o := o) (k := 8) (by omega)
    rw [off, ← gf_add] at this
    exact Ag.word hw this
  -- The block for the new row.
  have hrs : (atLen t z).regions (ghosts m0 []) = frameReg m0 :: [] := rfl
  refine P.walk H (psIn g m0) hp (len_ok t ht z hz) (bs := []) ⟨rfl, rfl, rfl, rfl, rfl⟩ hrs (fun _ h ↦ by cases h) .nil hpc ⟨hbx, h14.trans (frame_ptr H hrs _).symm, trivial⟩ (fs := [(tr t + 16, .lit (4 + 4 * z))]) (ms := [])
    ⟨by show FW _ _ _ (BitVec.ofNat 64 _).toNat; rw [nat (by omega)]; exact w2, trivial⟩ trivial trivial trivial (c := (0, 0)) (.inl rfl) (fun w hw p hp' ↦ by rw [List.mem_singleton.mp hw] at hp'; cases hp') hs ⟨fun st1 G1 hs1 hlv ↦ ?_, trivial⟩
  obtain ⟨P1, q1⟩ := hlv rfl
  obtain ⟨-, f1, -, r1, x1, -⟩ := G1.live rfl
  have hst1 := G1.stop _ rfl
  refine Path.alloc H (psIn g m0) hal hSr hop P1 hst1.1 (n := 96) (by rw [r1.1]; rfl) (by rw [r1.2.1]; rfl) (by decide) hs1 fun st2 σ2 l2' hcs P2 ha2 ↦ ?_
  rcases hcs with ⟨hx, rfl, why⟩ | ⟨hx, h8, rfl⟩
  · exact refused (c := st1) H hp ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ null_ok.1 null_ok.2 rfl rfl rfl rfl rfl (.head _) P2 (ha2.pc.trans hst1.2) hx why ha2.answered (by decide) hst1.2 last_called rfl stop
  generalize hq : reg st2.data .rax = q at hx h8 P2
  have y2 : ∀ {o v : Nat}, o + 8 ≤ 3072 → v < 2 ^ 64 → FW m0 st1.data o (BitVec.ofNat 64 v).toNat → FW m0 st2.data o v := fun h1 h2 h3 ↦ ha2.frame.word rfl h1 (word_nat h2 h3)
  obtain ⟨x40, x56, x96, x128, x160, -, -⟩ := x1
  have y40 : FW m0 st2.data 40 (4 - 4 * z) := y2 (by decide) (by omega) x40
  have y56 : FW m0 st2.data 56 (104 * t) := y2 (by decide) (by omega) x56
  have y96 : FW m0 st2.data 96 4 := y2 (by decide) (by omega) x96
  have y128 : FW m0 st2.data 128 z := y2 (by decide) (by omega) x128
  have y160 : FW m0 st2.data 160 (4 + 4 * z) := y2 (by decide) (by omega) x160
  have hqn : (q, 96) ∉ hold := fun h ↦ by
    have nd := (List.nodup_cons.mp (List.perm_middle.nodup_iff.mp (own_nodup P2.kept))).1
    rw [← hH] at h
    exact nd ((List.mem_append.mp h).elim (fun h ↦ List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _))
  let vs2 : List (BitVec 64) := [0, 0, q, b.op, BitVec.ofNat 64 s.ones.length]
  have hrs2 : (atBlock t).regions (ghosts m0 vs2) = frameReg m0 :: [] := rfl
  refine P2.walk H (psIn g m0) hp (block_ok t ht) (bs := []) ⟨rfl, rfl, rfl, rfl, rfl⟩ hrs2 (fun _ h ↦ by cases h) .nil (ha2.pc.trans hst1.2) ⟨hq, ((ha2.regs .r14 rfl).trans r1.2.2.1).trans ((frame_ptr H hrs _).trans (frame_ptr H hrs2 _).symm), trivial⟩
    (fs := [(tr t + 80, .var 21), (tr t + 88, .var 22)]) (ms := []) ⟨stw P2.frame (by decide) w80, by show FW _ _ _ (BitVec.ofNat 64 _).toNat; rw [nat (by omega)]; exact stw P2.frame (by decide) w88, trivial⟩ trivial trivial trivial
    (c := (0, 0)) (.inl rfl) (fun w hw p hp' ↦ ?_) ha2.reach ⟨fun st3 G3 _ _ ↦ ?_, fun st3 G3 hs3 hlv ↦ ?_, trivial⟩
  · simp only [wBlock, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> cases hp'
  · exact absurd (of_decide_eq_true ((zero_eval (x := .var 20)).symm.trans G3.conds.1)) hx
  obtain ⟨P3, q3⟩ := hlv rfl
  obtain ⟨-, f3, -, r3, x3, -⟩ := G3.live rfl
  have e16 : (Sym.bin .shl .W64 (.var 22) (.lit 4)).eval ((atBlock t).envAt k (ghosts m0 vs2) st2.data) = BitVec.ofNat 64 (16 * s.ones.length) := shl4 _
  have Q : Halve.Src hold st3.data b.op b.ocap s.ones := ⟨Ag.ranges St.ones (Buf.ag (b := oldO b) (z := 16) P3.own hoh St.ocap), hoh, St.ocap, fun r hr ↦ by have := hends r hr; have := A.ok.sorted.2 r hr; omega, by omega⟩
  -- The runs are halved.
  refine Halve.first H hp hmal hre hre' hSr hop (t := 0) (by decide) Q (P3.r13.trans h13) (b := q) (L := (Halve.hv 0).wr) (by decide) stop (fun st4 σ4 V hpc4 P4 a4 l4 c4 X4 B4 hs4 ↦ ?_) s.ones.length 0 (Nat.zero_add _) rfl st3 σ2 (G3.stop _ rfl)
    (Path.start P3.kept P3.tr P3.sub) (fun p hp' ↦ ?_) (r3.1.trans (BitVec.add_zero _).symm) (r3.2.1.trans e16) (r3.2.2.1.trans (by show BinOp.add.apply .W64 b.op _ = _; rw [e16, add64])) hs3
  swap
  · obtain rfl := List.mem_singleton.mp (show p ∈ [(Reg64.r12, 48)] from hp')
    exact ⟨x3.1, r3.2.2.2.1⟩
  have PP4 := P3.join P4 (fun _ h ↦ h) halve_wr.1
  have y4 : ∀ {o v : Nat}, o ∈ [56, 96, 128, 160, 224, 1440] → o + 8 ≤ 3072 → FW m0 st3.data o v → FW m0 st4.data o v := fun h1 h2 h3 ↦ P4.frame.word (halve_wr.2 _ h1) h2 h3
  have z3 : ∀ {o v : Nat}, clear [(48, 56), (224, 232), (1440, 1448)] o 8 = true → o + 8 ≤ 3072 → FW m0 st2.data o v → FW m0 st3.data o v := fun h1 h2 h3 ↦ f3.word h1 h2 h3
  have ptr2 : ∀ o, (at0 o).eval ((atBlock t).envAt k (ghosts m0 vs2) st2.data) = gf m0 o := fun o ↦ frame_ptr H hrs2 o
  have v224 : FW m0 st4.data 224 (gf m0 (tr t)).toNat := y4 (by decide) (by decide) (ptr2 (tr t) ▸ x3.2.1)
  have v1440 : FW m0 st4.data 1440 (gf m0 (tr t + 72)).toNat := y4 (by decide) (by decide) (ptr2 (tr t + 72) ▸ x3.2.2.1)
  have v40 : FW m0 st3.data 40 (4 - 4 * z) := z3 rfl (by decide) y40
  have v40 : FW m0 st4.data 40 (4 - 4 * z) := P4.frame.word (by decide) (by decide) v40
  have v56 : FW m0 st4.data 56 (104 * t) := y4 (by decide) (by decide) (z3 (o := 56) rfl (by decide) y56)
  have v96 : FW m0 st4.data 96 4 := y4 (by decide) (by decide) (z3 (o := 96) rfl (by decide) y96)
  have v128 : FW m0 st4.data 128 z := y4 (by decide) (by decide) (z3 (o := 128) rfl (by decide) y128)
  have v160 : FW m0 st4.data 160 (4 + 4 * z) := y4 (by decide) (by decide) (z3 (o := 160) rfl (by decide) y160)
  have hVs : V.cap < 2 ^ 63 := by
    by_cases h0 : V.cap = 0
    · omega
    · have := (own_live P4.kept (b := (V.ptr, 16 * V.cap)) (List.mem_append_right _ (List.mem_append_left _ (by rw [Buf.block, ite_eq_right h0]; exact List.mem_singleton_self _)))).2.2.2.1
      simp only at this; omega
  have hnl : (coarsen s.ones 1).length < 2 ^ 64 := by have := X4.le; omega
  have subh : ∀ x ∈ hold ++ V.block 16, x ∈ l1 ++ (V.block 16 ++ ((q, 96) :: ((oldV b).block 24 ++ ((oldO b).block 16 ++ rst)))) := fun x hx ↦ (List.mem_append.mp hx).elim (PP4.sub x) fun h ↦ List.mem_append_right _ (List.mem_append_left _ h)
  have P5 : Path' wrF (hold ++ V.block 16) st4.data lines (depth m0) l1 _ σ4 pv sp bytes st4.data := Path.start PP4.kept PP4.tr subh
  have hqn5 : (q, 96) ∉ hold ++ V.block 16 := fun h ↦ (List.mem_append.mp h).elim hqn fun h ↦ by
    have nd := (List.nodup_append.mp (own_nodup PP4.kept)).2.1
    exact (List.nodup_append.mp nd).2.2 _ h _ List.mem_cons_self rfl
  have hqm : (q, 96) ∈ l1 ++ (V.block 16 ++ ((q, 96) :: ((oldV b).block 24 ++ ((oldO b).block 16 ++ rst)))) := List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)
  -- The closure's environment, and its call.
  let vs4 : List (BitVec 64) := [0, 0, BitVec.ofNat 64 V.cap, V.ptr, BitVec.ofNat 64 (coarsen s.ones 1).length, q]
  have hrs4 : (atCall t z).regions (ghosts m0 vs4) = frameReg m0 :: [] := rfl
  have ptr4 : ∀ o, (at0 o).eval ((atCall t z).envAt k (ghosts m0 vs4) st4.data) = gf m0 o := fun o ↦ frame_ptr H hrs4 o
  refine P5.walk H (psIn g m0) hp (call_ok t ht z hz) (bs := []) ⟨rfl, rfl, rfl, rfl, rfl⟩ hrs4 (fun _ h ↦ by cases h) .nil hpc4 ⟨c4, a4, l4, B4 (.r12, 48) (.head _), trivial⟩
    (fs := [(224, at0 (tr t)), (160, .lit (4 + 4 * z)), (128, .lit z)]) (ms := [])
    ⟨by show FW _ _ _ ((at0 (tr t)).eval ((atCall t z).envAt k (ghosts m0 vs4) st4.data)).toNat; rw [ptr4]; exact v224, by show FW _ _ _ (BitVec.ofNat 64 _).toNat; rw [nat (by omega)]; exact v160, by show FW _ _ _ (BitVec.ofNat 64 _).toNat; rw [nat (by omega)]; exact v128, trivial⟩ trivial trivial trivial (c := (0, 0)) (.inl rfl)
    (fun w hw p hp' ↦ by rw [List.mem_singleton.mp hw] at hp'; cases hp') hs4 ⟨fun st5 G5 hs5 hlv ↦ ?_, trivial⟩
  obtain ⟨P5', -⟩ := hlv rfl
  obtain ⟨-, f5, -, r5, x5, -⟩ := G5.live rfl
  have f5 : FrSame m0 [(1472, 1496), (1680, 1696), (2128, 2144), (2448, 2456)] st4.data.dmem st5.data.dmem := f5
  have hst5 := G5.stop _ rfl
  have F5 : FrSame m0 wrF st.data.dmem st5.data.dmem := PP4.frame.into f5 (by decide)
  have own5 : OwnSame hold st.data.dmem st5.data.dmem := PP4.own.trans (P5'.own.sub fun x hx ↦ List.mem_append_left _ hx)
  have hc5 : EsAt st5.data.dmem (gf m0 1216) [c] := Ag.es hc (F5.ag (o := 1216) (show clear wrF 1216 24 = true by decide) (show 1216 + 24 ≤ 3072 by decide))
  have x5' : FW m0 st5.data 1472 V.cap ∧ FW m0 st5.data 1480 V.ptr.toNat ∧ FW m0 st5.data 1488 (coarsen s.ones 1).length := ⟨word_nat (by omega) x5.1, x5.2.1, word_nat hnl x5.2.2.1⟩
  have vAt : V.At st5.data.dmem (gf m0 1472) (coarsen s.ones 1).length := ⟨by have := usize_fw (o := 1472) (i := 0) x5'.1; rwa [off, BitVec.add_zero] at this, usize_fw x5'.2.1, usize_fw x5'.2.2, X4.le, hVs, X4.ne, X4.aligned⟩
  have hv5 : EsAt st5.data.dmem b.vp s.values.toList := Ag.es St.values (by rw [Array.length_toList]; exact Buf.ag (b := oldV b) (z := 24) own5 hvh St.vcap)
  have I : WinIn m0 (tr t) (oldV b) s.values V (coarsen s.ones 1) c (hold ++ V.block 16) st5.data := by
    refine ⟨?_, ⟨hv5, St.vcap, fun x hx ↦ List.mem_append_left _ (hvh x hx)⟩, ⟨vAt, Ag.ranges X4.ranges (Buf.ag (b := V) (z := 16) P5'.own (fun x hx ↦ List.mem_append_right _ hx) X4.le), fun x hx ↦ List.mem_append_right _ hx⟩, hc5, ?_, ?_, ?_, ?_⟩
    · obtain ⟨cap, u0, u1, u2, u3⟩ := V0
      have a : Ag st.data.dmem st5.data.dmem (gf m0 (tr t)) 24 := (F5.ag cs htr).head (by omega)
      exact ⟨cap, Ag.usize u0 (a.head (by omega)), Ag.usize u1 (a.part (by omega)), Ag.usize u2 (a.part (by omega)), u3⟩
    · exact ptr4 1472 ▸ x5.2.2.2.2.2.1
    · exact ptr4 1680 ▸ x5.2.2.2.2.2.2.1
    · exact ptr4 (tr t) ▸ x5.2.2.2.1
    · exact ptr4 1216 ▸ x5.2.2.2.2.1
  obtain ⟨r5di, r5si, r5dx, r5cx, r5bx, r512, r514, r515, r5bp, r513, -⟩ := r5
  refine win_call H hop Rt hT hfw hSr P5' hst5.1 (by omega) I hqm hqn5 h8 (r5di.trans (ptr4 2128)) (base := 0) (by rw [r5si]; rfl) r5dx (n := z) (by rw [r5cx]; exact nat (by omega)) (by omega) (by omega) St.wrap (ProverAsm.Model.Gkr.sorted_coarsen A.ok.sorted 1) hs5
    fun st6 hpc6 P6 f6 rs6 o6 W6 hs6 ↦ ?_
  have F6 := F5.into f6 (by unfold within; rfl)
  have y6 : ∀ {o v : Nat}, o + 8 ≤ 3072 → FW m0 st5.data o v → FW m0 st6.data o v := fun h1 h2 ↦ f6.word rfl h1 h2
  have y5 : ∀ {o v : Nat}, clear [(1472, 1496), (1680, 1696), (2128, 2144), (2448, 2456)] o 8 = true → o + 8 ≤ 3072 → FW m0 st4.data o v → FW m0 st5.data o v := fun h1 h2 h3 ↦ f5.word h1 h2 h3
  have n5 : FW m0 st5.data 2864 N ∧ FW m0 st5.data 2880 N := ⟨F5.word (by decide) (by decide) n0, F5.word (by decide) (by decide) n1⟩
  have W6' : EsAt st6.data.dmem q (LayerState.foldedRows s.values c (coarsen s.ones 1) 0 z).toList := W6
  have hqa : q ≠ 0 ∧ q.toNat % 8 = 0 := ⟨hx, h8⟩
  have hVa : V.ptr ≠ 0 ∧ V.ptr.toNat % 8 = 0 ∧ V.cap < 2 ^ 63 ∧ (coarsen s.ones 1).length ≤ V.cap := ⟨X4.ne, X4.aligned, hVs, X4.le⟩
  have v56' := y5 (by decide) (by decide) v56
  have v96' := y5 (by decide) (by decide) v96
  have v1440' := y5 (by decide) (by decide) v1440
  have fin : ∀ st7 : MachineState, st7.pc = Host.addrOf (k + 6056) → Path' wrF (hold ++ V.block 16) st4.data lines (depth m0) l1 (V.block 16 ++ ((q, 96) :: ((oldV b).block 24 ++ ((oldO b).block 16 ++ rst)))) σ4 pv sp bytes st7.data →
      FrSame m0 [] st5.data.dmem st7.data.dmem → EsAt st7.data.dmem q (ProverAsm.Model.Gkr.foldRowList s.values c 0) → reg st7.data .rbx = gf m0 (tr t) → reg st7.data .r12 = q → Reaches s0 st7 → Eventually (step1 Host.exe) R st7 := by
    intro st7 hpc7 P7 f7 hes7 bx7 h127 hs7
    have F7 := F5.into f7 (by unfold within; rfl)
    have y7 : ∀ {o v : Nat}, o + 8 ≤ 3072 → FW m0 st5.data o v → FW m0 st7.data o v := fun h1 h2 ↦ f7.word rfl h1 h2
    refine store_tree H hp hop hfree hSr ht (q := q) (V := V) A hg (F7.ag cst (by omega)) hl hnl P7 (stw (o := 0) F7 (by decide) w0) (stw F7 (by decide) w1) (stw F7 (by decide) w72) (stw F7 (by decide) w80) (stw F7 (by decide) w96) (y7 (by decide) v96')
      (y7 (by decide) x5'.1) (y7 (by decide) x5'.2.1) (y7 (by decide) x5'.2.2) (y7 (by decide) v1440') (y7 (by decide) v56') (y7 (by decide) n5.1) (y7 (by decide) n5.2) hqa hVa hes7
      (Ag.ranges X4.ranges (Buf.ag (b := V) (z := 16) P7.own (fun x hx ↦ List.mem_append_right _ hx) X4.le)) bx7 h127 hpc7 hs7 fun st' σ'' hpc' P8 T8 bx8 hs8 ↦ cont st' σ'' q V hpc' ?_ T8 bx8 hs8
    have hsub : ∀ x ∈ l1 ++ rst, x ∈ l1 ++ (V.block 16 ++ ((q, 96) :: rst)) := fun x hx ↦ (List.mem_append.mp hx).elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ h))
    exact ((PP4.widen cw).less hrh).join (((P7.widen cw).less fun x hx ↦ List.mem_append_left _ (hrh x hx)).join P8 hsub (wr_self t ht)) (fun _ h ↦ h) (wr_self t ht)
  -- One pair of rows, or the odd one.
  have hpc6' : st6.pc = Host.addrOf (k + 5658) := hpc6.trans hst5.2
  have bx6 : reg st6.data .rbx = gf m0 (tr t) := (rs6 .rbx rfl).trans (r5bx.trans (ptr4 _))
  have v6 : FW m0 st6.data 40 (4 - 4 * z) := y6 (by decide) (y5 (by decide) (by decide) v40)
  obtain rfl | rfl : z = 0 ∨ z = 1 := by omega
  · have hsz4 : s.values.size = 4 := by omega
    have own6 : OwnSame hold st5.data.dmem st6.data.dmem := fun x hx ↦ o6 x ((List.mem_append.mp (P5'.sub x (List.mem_append_left _ hx))).elim (fun h ↦ List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _)) fun e ↦ hqn (e ▸ hx)
    have hv6 : EsAt st6.data.dmem b.vp s.values.toList := Ag.es hv5 (by rw [Array.length_toList]; exact Buf.ag (b := oldV b) (z := 24) own6 hvh St.vcap)
    refine odd_row H hp Rt hT ht P6 (nq := 96) (by decide) hqm hqn5 (b := oldV b) (fun x hx ↦ List.mem_append_left _ (hvh x hx)) hsz4 (by have := St.vcap; show 4 ≤ b.vcap; omega) hv6 (c := c) (Ag.es hc5 (f6.ag (o := 1216) (show clear [] 1216 24 = true from rfl) (show 1216 + 24 ≤ 3072 by decide))) v6
      (stw F6 (by decide) w1) (stw F6 (by decide) w2) bx6 ((rs6 .r12 rfl).trans r512) (((P6.r13.trans P5.r13).trans PP4.r13).trans h13) ((rs6 .r14 rfl).trans r514) ((rs6 .r15 rfl).trans r515) hpc6' hs6 fun st7 hpc7 P7 f7 _ W7 bx7 h127 hs7 ↦ ?_
    exact fin st7 hpc7 P7 (f6.into f7 (by unfold within; rfl)) (by rw [last_odd hsz4]; exact W7) bx7 h127 hs7
  · let vs6 : List (BitVec 64) := [0, 0, q]
    have hrs6 : (atEven t).regions (ghosts m0 vs6) = frameReg m0 :: [] := rfl
    refine P6.walk H (psIn g m0) hp ⟨(even_ok t ht).1, rfl⟩ (bs := []) ⟨rfl, rfl, rfl, rfl, rfl⟩ hrs6 (fun _ h ↦ by cases h) .nil hpc6' ⟨bx6.trans (frame_ptr H hrs6 _).symm, (rs6 .r12 rfl).trans r512, trivial⟩ (fs := [(40, .lit 0)]) (ms := [])
      ⟨v6, trivial⟩ trivial trivial trivial (c := (0, 0)) (.inl rfl) (fun w hw p hp' ↦ by rw [List.mem_singleton.mp hw] at hp'; cases hp') hs6 ⟨fun st7 G7 hs7 hlv ↦ ?_, trivial⟩
    obtain ⟨P7, q7⟩ := hlv rfl
    obtain ⟨-, f7, -, r7, -, -⟩ := G7.live rfl
    have f7 : FrSame m0 [] st6.data.dmem st7.data.dmem := f7
    refine fin st7 (G7.stop _ rfl) P7 (f6.into f7 (by unfold within; rfl)) ?_ (r7.1.trans (frame_ptr H hrs6 _)) r7.2.1 hs7
    rw [← last_pair A.ok hg (by omega)]
    refine Ag.es W6' fun i hi ↦ ?_
    rw [show (LayerState.foldedRows s.values c (coarsen s.ones 1) 0 1).toList.length = 4 by rw [last_pair A.ok hg (by omega)]; rfl] at hi
    exact q7 _ (fun h ↦ P6.kept.own_stk H ((List.mem_append.mp hqm).elim (fun h ↦ List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _)) (ProverAsm.Bus.X64.LayoutTables.Clone.inRange_add (n := 96) (by omega)) h) fun h ↦ absurd rfl h

end

#guard_axioms fold_tree

end ProverAsm.Bus.X64.Products.Round.Last
