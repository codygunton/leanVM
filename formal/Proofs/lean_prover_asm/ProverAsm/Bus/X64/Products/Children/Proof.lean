module

public import ProverAsm.Bus.X64.Products.Frame
public import ProverAsm.Bus.X64.Products.Kit.Scalar
public import ProverX64V3Clmul.Runtime.StopIn
import ProverAsm.Bus.X64.Products.Children.Turn
import all ProverAsm.Bus.X64.Products.Children.Turn
import ProverAsm.Bus.X64.Products.Children.Fill
import all ProverAsm.Bus.X64.Products.Children.Fill
import ProverAsm.Bus.X64.Products.Children.Point
import all ProverAsm.Bus.X64.Products.Children.Point
import ProverAsm.Bus.X64.Products.Children.Walks
import all ProverAsm.Bus.X64.Products.Children.Walks
import ProverAsm.Bus.X64.Products.Children.Model
import ProverAsm.Bus.X64.Products.Round.Bytes
import ProverAsm.Bus.X64.Products.Roots.Proof
import all ProverAsm.Bus.X64.Products.Roots.Proof
import ProverAsm.Bus.X64.Products.Begin.Copy
import all ProverAsm.Bus.X64.Products.Begin.Copy
import ProverAsm.Bus.X64.Products.Begin.Entry
import all ProverAsm.Bus.X64.Products.Begin.Entry
import ProverAsm.Bus.X64.Products.Keep
import ProverAsm.Bus.X64.LayoutTables.Pair.Facts
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Transcript.X64Tier.Common
import ProverAsm.Model.Gkr.Products.Walk
import ProverAsm.Heavy

/-!
# The children of a step of two levels (2689 to the next step or the walk's end)

- `layer_bufs`: the twelve buffers of the three trees' states, as the code frees them. `free_layers`: their `free`s.
- `children_part`: the part `Parts.children`. Its one other end is a refused allocation: of `add_scalar`, of the next point's buffer, or of its growth.
-/

namespace ProverAsm.Bus.X64.Products.Children

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages ProverAsm.Contract.Bus.Callees
open ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Frame ProverAsm.Bus.X64.Products.Roots
open ProverAsm.Statement.TranscriptTier (VecHdr DuplexSpec duplexStack addScalarStack rcSize RcAt)
open ProverAsm.Statement.RawVec (coreReserveSym)
open ProverX64V3Clmul.Runtime (AllocAbort ReserveStopFor)
open ProverAsm.Bus.X64.Products.Begin (eq64 add64 mul64 ofNat_word)
open ProverX64V3Clmul.Bus.GkrProveProductsWith (jumpTargets)
open ProverAsm.Statement.Transcript (sampled)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

/-- The buffer `u` of the three trees' states, with the size of its elements. -/
def bufAt (L : Fin 3 → TreeBufs) (u : Nat) : Buf × Nat :=
  let b := L ⟨u / 4 % 3, Nat.mod_lt _ (by decide)⟩
  [(⟨b.vp, b.vcap⟩, 24), (⟨b.gp, b.gcap⟩, 1536), (⟨b.sp, b.scap⟩, 1536), (⟨b.op, b.ocap⟩, 16)].getD (u % 4) (⟨0, 0⟩, 1)

/-- The blocks of the buffers from `u` on, with `n` buffers left. -/
def leftBlocks (L : Fin 3 → TreeBufs) : Nat → Nat → List (BitVec 64 × Nat)
  | 0, _ => []
  | n + 1, u => (bufAt L u).1.block (bufAt L u).2 ++ leftBlocks L n (u + 1)

theorem filter_block {z : Nat} (hz : 0 < z) (p : BitVec 64) (c : Nat) (l : List (BitVec 64 × Nat)) : ((p, z * c) :: l).filter (0 < ·.2) = (Buf.mk p c).block z ++ l.filter (0 < ·.2) := by
  by_cases hc : c = 0
  · subst hc
    rw [List.filter_cons_of_neg (by simp), show (Buf.mk p 0).block z = [] from rfl, List.nil_append]
  · rw [List.filter_cons_of_pos (by simpa using Nat.mul_pos hz (Nat.pos_of_ne_zero hc)), show (Buf.mk p c).block z = [(p, z * c)] by rw [Buf.block, ite_eq_right hc], List.singleton_append]

/-- **The blocks of the three states are those of the twelve buffers.** -/
theorem layer_bufs (L : Fin 3 → TreeBufs) : ((List.finRange 3).flatMap fun t ↦ (L t).blocks) = leftBlocks L 12 0 := by
  have h : ∀ t, (L t).blocks = (Buf.mk (L t).vp (L t).vcap).block 24 ++ ((Buf.mk (L t).gp (L t).gcap).block 1536 ++ ((Buf.mk (L t).sp (L t).scap).block 1536 ++ (Buf.mk (L t).op (L t).ocap).block 16)) := fun t ↦ by
    unfold TreeBufs.blocks LayerBufs.blocks
    rw [filter_block (by decide), filter_block (by decide), filter_block (by decide), List.filter_nil, List.append_nil, List.append_assoc, List.append_assoc]
  rw [show List.finRange 3 = [0, 1, 2] from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, h]
  simp only [leftBlocks, bufAt, List.append_nil, List.append_assoc]
  rfl

theorem left_le (D : Nat) : ∀ j, leftAt D j ≤ D
  | 0 => le_rfl
  | j + 1 => (Nat.sub_le _ _).trans (left_le D j)

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 h0 : MachineData} {k : Nat} {s0 st : MachineState}
  {lines : Nat → BitVec 64 × Nat} {Q : MachineState → Prop} {hold l1 l2 : List (BitVec 64 × Nat)} {pv : VecHdr} {sp sp' : Sponge} {bytes bytes' : List UInt8} {σ0 : RtState}

local notation "Path'" => Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 Reg64.rdx) g.ps
local notation "Home'" => Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0

omit [Host] in
/-- The words of the buffer `u`. -/
theorem buf_words {d : MachineData} {L : Fin 3 → TreeBufs} {ls : Fin 3 → Layer} {tb : Fin 3 → Array E} {i : Nat} (h : ∀ t : Fin 3, TreeStateAt d.dmem (gf m0 (1808 + 104 * t.val)) (L t) (ls t) (tb t) i) {u : Nat} (hu : u < 12) :
    FW m0 d (hdrAt u) (bufAt L u).1.cap ∧ FW m0 d (hdrAt u + 8) (bufAt L u).1.ptr.toNat := by
  have w : ∀ {t : Fin 3} {o n : Nat}, UsizeAt d.dmem (off (gf m0 (1808 + 104 * t.val)) o) n → FW m0 d (1808 + 104 * t.val + o) n := fun h ↦ by
    unfold FW; rw [gf_add]; exact ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt h
  have w0 : ∀ {t : Fin 3} {n : Nat}, UsizeAt d.dmem (gf m0 (1808 + 104 * t.val)) n → FW m0 d (1808 + 104 * t.val) n := fun h ↦ ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt h
  have a : ∀ t : Fin 3, ∀ v < 4, FW m0 d (1808 + 104 * t.val + 24 * v) ([(Buf.mk (L t).vp (L t).vcap), ⟨(L t).gp, (L t).gcap⟩, ⟨(L t).sp, (L t).scap⟩, ⟨(L t).op, (L t).ocap⟩].getD v ⟨0, 0⟩).cap ∧
      FW m0 d (1808 + 104 * t.val + 24 * v + 8) ([(Buf.mk (L t).vp (L t).vcap), ⟨(L t).gp, (L t).gcap⟩, ⟨(L t).sp, (L t).scap⟩, ⟨(L t).op, (L t).ocap⟩].getD v ⟨0, 0⟩).ptr.toNat := fun t v hv ↦ by
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := (h t).bufs
    have b8 := (h t).onesCap.1
    interval_cases v
    exacts [⟨w0 b1, w b2⟩, ⟨w b3, w (o := 32) b4⟩, ⟨w b5, w (o := 56) b6⟩, ⟨w b8, w (o := 80) b7⟩]
  interval_cases u
  exacts [a 0 0 (by decide), a 0 1 (by decide), a 0 2 (by decide), a 0 3 (by decide), a 1 0 (by decide), a 1 1 (by decide), a 1 2 (by decide), a 1 3 (by decide), a 2 0 (by decide), a 2 1 (by decide), a 2 2 (by decide), a 2 3 (by decide)]

/-- **What is known between two `free`s** of the layers' buffers: the point; R14, from the first on, the number of levels left; the point's length at 80 after the last. -/
structure Freeing (m0 : MachineData) (b : Buf) (z : List E) (n u : Nat) (m : MachineData) : Prop where
  point : PointDone m0 b z m
  r14 : u ≠ 0 → reg m .r14 = BitVec.ofNat 64 n
  len : u = 12 → FW m0 m 80 z.length

/-- What a leaf of the `free` of the buffer `u` has. -/
def leafOk (u : Nat) (S0 S1 : SState) : Bool :=
  let lim : List (Nat × Nat) := if u = 11 then [(80, 88)] else []
  PathLeaf S0 8 lim pointL && (PathLeaf S1 0 lim pointL && decide (S1.reg .rdi = some (.var 21))) && [S0, S1].all fun S ↦ decide (S.reg .r12 = some (.reg .r12)) && decide (S.reg .r15 = some (.reg .r15)) && decide (S.reg .r14 = some (if u = 0 then .var 22 else .reg .r14)) &&
    (if u = 11 then hasWord (atL u) S 0 88 (.reg .r12) else true)

variable (H : Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0) (hp : Placed productsCode k)
include H hp

/-- **The `free` of the layers' buffer `u`**, if it has a block. -/
theorem free_layer (hop : ∀ b ∈ openBlocks g.ps.heap, b ∈ σ.live) (hfree : FreeSpec rt Sr) (hSr : Sr + 3184 ≤ S) {L : Fin 3 → TreeBufs} {n u N : Nat} {b : Buf} {z : List E}
    (hw12 : FW m0 st.data (hdrAt u) (bufAt L u).1.cap ∧ FW m0 st.data (hdrAt u + 8) (bufAt L u).1.ptr.toNat) (hleft : FW m0 st.data 2584 N)
    (P : Path' pointL hold h0 lines (depth m0) l1 (b.block 24 ++ leftBlocks L (n + 1) u) σ' pv sp bytes st.data) (F : Freeing m0 b z N u st.data) (hhold : ∀ x ∈ hold, x ∈ l1) {S0 S1 : SState}
    (hw : run productsCode jumpTargets cutsW (atL u).i (atL u).S = some [⟨[(.cmp .eq .W64 (.var 20) (.lit 0), true)], S0, .at (freeAt.getD (u + 1) 0)⟩, ⟨[(.cmp .eq .W64 (.var 20) (.lit 0), false)], S1, .call "free" (freeAt.getD (u + 1) 0)⟩])
    (hok : leafOk u S0 S1 = true) (hpc : st.pc = Host.addrOf (k + freeAt.getD u 0)) (hs : Reaches s0 st)
    (cont : ∀ st' σ'', st'.pc = Host.addrOf (k + freeAt.getD (u + 1) 0) → Path' pointL hold h0 lines (depth m0) l1 (b.block 24 ++ leftBlocks L n (u + 1)) σ'' pv sp bytes st'.data → Freeing m0 b z N (u + 1) st'.data →
      FrSame m0 [(80, 88)] st.data.dmem st'.data.dmem → Reaches s0 st' → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  simp only [leafOk, Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil, Bool.and_true] at hok
  obtain ⟨⟨o0, o1⟩, ⟨⟨⟨a0, a3⟩, a1⟩, a2⟩, ⟨⟨b0, b3⟩, b1⟩, b2⟩ := hok
  have hperm : (leftBlocks L (n + 1) u ++ b.block 24).Perm (b.block 24 ++ leftBlocks L (n + 1) u) := List.perm_append_comm
  have P' := P.perm hperm
  rw [leftBlocks, List.append_assoc] at P'
  refine P'.free_if H (psIn g m0) hfree hSr hp (xs := []) (ws := [fw 2584 (.var 22)]) (vs := [BitVec.ofNat 64 N]) (x := 0) (o := hdrAt u) hw o0 o1 hw12.1 hw12.2 hpc (fun _ h ↦ by cases h)
    (fun w hw' ↦ by rw [List.mem_singleton.mp hw']; exact frame_in H (A := atL u) rfl (.ofNat hleft)) (fun _ h ↦ h) (fun x hx ↦ List.mem_append_left _ (hhold x hx)) hop hs fun st1 st2 σ'' S2 hS hm hpc2 P2 f2 f12 o2 r2 hs2 ↦ ?_
  have g12 : S2.reg .r12 = some (.reg .r12) := by rcases hS with rfl | rfl <;> assumption
  have g15 : S2.reg .r15 = some (.reg .r15) := by rcases hS with rfl | rfl <;> assumption
  have g14 : S2.reg .r14 = some (if u = 0 then .var 22 else .reg .r14) := by rcases hS with rfl | rfl <;> assumption
  have gw : (if u = 11 then hasWord (atL u) S2 0 88 (.reg .r12) else true) = true := by rcases hS with rfl | rfl <;> assumption
  have hz : z.length < 2 ^ 64 := F.point.head.len.1
  have e12 : reg st2.data .r12 = reg st.data .r12 := (r2 .r12 rfl).trans (hm.regs _ _ g12)
  have fL : FrSame m0 [(80, 88)] st.data.dmem st2.data.dmem := FrSame.into (fun _ _ _ ↦ rfl) f2 (by split <;> rfl)
  refine cont st2 σ'' hpc2 (P2.perm List.perm_append_comm) ⟨⟨F.point.head.keep (fL.ag rfl (by decide)), F.point.some, Ag.es F.point.es (Buf.ag o2 (fun x hx ↦ List.mem_append_right _ (List.mem_append_right _ hx)) F.point.head.le), e12.trans F.point.r12,
      ((r2 .r15 rfl).trans (hm.regs _ _ g15)).trans F.point.r15⟩,
    fun _ ↦ ?_, fun h12 ↦ ?_⟩ fL hs2
  · refine (r2 .r14 rfl).trans ((hm.regs _ _ g14).trans ?_)
    split
    · rfl
    · rename_i h; exact F.r14 h
  · rw [ite_eq_left (by omega)] at gw
    have w := leaf_word hm gw (show ((atL u).regions _)[0]? = some (frameReg m0) from rfl)
    rw [show (88 : Nat) = 80 + 8 from rfl, H.slot] at w
    have e : (reg st.data .r12).toNat = z.length := by rw [F.point.r12]; exact ofNat_word hz
    exact f12.word rfl (by decide) (e ▸ w)

omit [Host] H hp in
/-- The walks of the twelve `free`s. -/
theorem layer_walks : ∀ u < 12, ∃ S0 S1, run productsCode jumpTargets cutsW (atL u).i (atL u).S =
    some [⟨[(.cmp .eq .W64 (.var 20) (.lit 0), true)], S0, .at (freeAt.getD (u + 1) 0)⟩, ⟨[(.cmp .eq .W64 (.var 20) (.lit 0), false)], S1, .call "free" (freeAt.getD (u + 1) 0)⟩] ∧ leafOk u S0 S1 = true := fun u hu ↦ by
  interval_cases u
  exacts [⟨_, _, wL0, by decide +kernel⟩, ⟨_, _, wL1, by decide +kernel⟩, ⟨_, _, wL2, by decide +kernel⟩, ⟨_, _, wL3, by decide +kernel⟩, ⟨_, _, wL4, by decide +kernel⟩, ⟨_, _, wL5, by decide +kernel⟩,
    ⟨_, _, wL6, by decide +kernel⟩, ⟨_, _, wL7, by decide +kernel⟩, ⟨_, _, wL8, by decide +kernel⟩, ⟨_, _, wL9, by decide +kernel⟩, ⟨_, _, wL10, by decide +kernel⟩, ⟨_, _, wL11, by decide +kernel⟩]

/-- **The layers' buffers are freed** (3031 to 3093), from the buffer `u` on. -/
theorem free_layers (hop : ∀ b ∈ openBlocks g.ps.heap, b ∈ σ.live) (hfree : FreeSpec rt Sr) (hSr : Sr + 3184 ≤ S) {L : Fin 3 → TreeBufs} {N : Nat} {b : Buf} {z : List E}
    (hw12 : ∀ u < 12, FW m0 h0 (hdrAt u) (bufAt L u).1.cap ∧ FW m0 h0 (hdrAt u + 8) (bufAt L u).1.ptr.toNat) (hleft : FW m0 h0 2584 N) (hhold : ∀ x ∈ hold, x ∈ l1) :
    ∀ n u σ' (st : MachineState), u + n = 12 → Path' pointL hold h0 lines (depth m0) l1 (b.block 24 ++ leftBlocks L n u) σ' pv sp bytes st.data → Freeing m0 b z N u st.data → st.pc = Host.addrOf (k + freeAt.getD u 0) → Reaches s0 st →
      (∀ st' σ'', st'.pc = Host.addrOf (k + 3093) → Path' pointL hold h0 lines (depth m0) l1 (b.block 24) σ'' pv sp bytes st'.data → Freeing m0 b z N 12 st'.data → FrSame m0 [(80, 88)] st.data.dmem st'.data.dmem → Reaches s0 st' →
        Eventually (step1 Host.exe) Q st') → Eventually (step1 Host.exe) Q st
  | 0, u, σ', st, hu, P, F, hpc, hs, cont => by
    obtain rfl : u = 12 := hu
    rw [leftBlocks, List.append_nil] at P
    exact cont st σ' hpc P F (fun _ _ _ ↦ rfl) hs
  | n + 1, u, σ', st, hu, P, F, hpc, hs, cont => by
    have hu12 : u < 12 := by omega
    obtain ⟨S0, S1, hw, hok⟩ := layer_walks u hu12
    have w := hw12 u hu12
    have c : clear pointL (hdrAt u) = true ∧ clear pointL (hdrAt u + 8) = true ∧ hdrAt u + 16 ≤ 3072 := by clear * - hu12; interval_cases u <;> decide
    refine free_layer H hp hop hfree hSr ⟨P.frame.word c.1 (by omega) w.1, P.frame.word c.2.1 (by omega) w.2⟩ (P.frame.word rfl (by decide) hleft) P F hhold hw hok hpc hs fun st1 σ1 hpc1 P1 F1 f1 hs1 ↦ ?_
    exact free_layers hop hfree hSr hw12 hleft hhold n (u + 1) σ1 st1 (by omega) P1 F1 hpc1 hs1 fun st2 σ2 hpc2 P2 F2 f2 hs2 ↦ cont st2 σ2 hpc2 P2 F2 (f1.into f2 rfl) hs2

/-- **The head of the next step, or the walk's end** (3093), from the state at the children's head `h0`. -/
theorem finish (hD60 : g.D < 60) {B : Bufs} {j N : Nat} {b : Buf} {z vs : List E} (hN : N + 2 = leftAt g.D j) (h2 : leftAt g.D j % 2 = 0) (hz : z.length = g.D - N)
    (h1 : Between rt S σ T pool wp tb cell sc g m0 N l2 sp' bytes' σ0 lines B h0) (h13 : reg h0 .r13 = BitVec.ofNat 64 (2 ^ 59))
    (hst : transcriptRun (gkrAt (layersOf g 0) (layersOf g 1) (layersOf g 2) g.D (j + 1)) g.ps.sponge = some (⟨vs, z⟩, sp, bytes)) (hvl : vs.length = 3) (hvs : EsAt st.data.dmem (gf m0 2944) vs)
    (P : Path' pointL (treesOf B g) h0 lines (depth m0) (treesOf B g) (b.block 24) σ' pv sp bytes st.data) (F : Freeing m0 b z N 12 st.data) (hpc : st.pc = Host.addrOf (k + 3093)) (hs : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st ↦ if leftAt g.D j = 2 then At k 1358 (Done rt S σ T pool wp tb cell sc g m0) st else At k 1457 (Step rt S σ T pool wp tb cell sc g m0 (j + 1)) st) st := by
  have hNs : leftAt g.D (j + 1) = N := by rw [leftAt, stepHeight, ite_eq_right (by omega)]; omega
  have hjD := left_le g.D j
  have hw := at_words (o := 488) F.point.head
  have hdep : FW m0 st.data 120 g.D := P.frame.word rfl (by decide) h1.fixed.depth
  have hn64 : N < 2 ^ 64 := by omega
  have hc64 : b.cap < 2 ^ 64 := F.point.head.cap.1
  let gs : List (BitVec 64) := [0, 0, BitVec.ofNat 64 b.cap, b.ptr, BitVec.ofNat 64 N, BitVec.ofNat 64 z.length, BitVec.ofNat 64 g.D]
  have hrs : atZ.regions (ghosts m0 gs) = frameReg m0 :: [] := rfl
  have tree := fun (u : Fin 3) ↦ (Roots.tree_mem (B := B) (g := g) u)
  -- what stays
  have core : ∀ {m' : MachineData}, Path' pointL (treesOf B g) h0 lines (depth m0) (treesOf B g) (b.block 24) σ' pv sp bytes m' → Between rt S σ T pool wp tb cell sc g m0 N (b.block 24) sp bytes σ' lines (setProof B pv) m' := fun {m'} P' ↦ by
    have fx := h1.fixed.keep P'.frame (by decide) P'.own fun x hx ↦ List.mem_append_left _ hx
    have en := h1.ends.keep P'.frame (by decide)
    have bt := fun u : Fin 3 ↦ (h1.trees u).keep (m' := m') (by
      have := (P'.frame.ag (o := 2624) (n := 72) (by decide) (by decide)).part (o := 24 * u.val) (k := 24) (by omega)
      rwa [off, ← gf_add] at this) P'.own (tree u)
    exact ⟨(kept_body H).mpr P'.kept, P'.rbp.trans h1.rbp, ⟨fx.ps, fx.inTask, fx.depth, fx.result, fx.runLen, fx.runPtr, fx.runs⟩, ⟨en.runBytes, en.runEnd, en.sponge, en.proof, en.rounds, en.error1, en.error2⟩,
      fun u ↦ ⟨(bt u).outer, (bt u).levels⟩, P'.tr⟩
  refine P.run H (psIn g m0) hp wZ hrs (fun _ h ↦ by cases h) .nil hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) ⟨trivial, trivial, trivial⟩ hs
    ⟨⟨8, [(32, 40), (80, 88), (2880, 2888)], depth m0, by decide +kernel, by omega, fun st1 hl hs1 P1 f1 s1 ↦ .done _ ?_⟩, ⟨8, [], depth m0, by decide +kernel, by omega, fun st1 hl hs1 P1 f1 s1 ↦ .done _ ?_⟩, trivial⟩
  · simp only [atZ, frameCut, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl
    · exact (P.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm
    · exact F.point.r12
    · exact F.r14 (by decide)
    · exact F.point.r15
  · simp only [atZ, frameCut, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl
    exacts [frame_in H hrs (.ofNat hw.1), frame_in H hrs (.ofNat (F.len rfl)), frame_in H hrs (.ofNat hdep)]
  all_goals
    have hes : EsAt st1.data.dmem b.ptr z := Ag.es F.point.es fun i hi ↦ s1 _ (by
      have hb : (b.ptr, 24 * b.cap) ∈ b.block 24 := by rw [Buf.block, ite_eq_right (by have := F.point.some; omega)]; exact List.mem_singleton_self _
      have := F.point.head.le
      exact P.kept.own_stk H (List.mem_append_right _ hb) (inRange_lt' (by simp only; omega)))
    have e : (!CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (BitVec.ofNat 64 N) (BitVec.ofNat 64 N)) (BitVec.ofNat 64 0)) = _ := hl.2.1.1
    rw [and_self64] at e
    have bt := core P1
  · have hN0 : N ≠ 0 := fun h ↦ by rw [h] at e; revert e; decide
    have tw := fun {o : Nat} {v : Sym} {n : Nat} (hx : hasWord atZ wZ.S0 0 (o + 8) v = true) (he : (v.eval (atZ.envAt k (ghosts m0 gs) st.data)).toNat = n) ↦ (he ▸ tmpl_word H hrs hl (o := o) (v := v) hx : FW m0 st1.data o n)
    rw [ite_eq_right (by omega)]
    refine ⟨hl.2.2, ⟨vs, z⟩, sp, bytes, σ', lines, setProof B pv, b, {
      state := hst
      more := by omega
      walking := ⟨by rw [hNs]; exact bt, P1.r13.trans h13⟩
      r14 := by rw [hNs]; exact tmpl_reg hl (show wZ.S0.reg .r14 = some (.var 22) by decide +kernel)
      r12 := (tmpl_reg hl (show wZ.S0.reg .r12 = some (.bin .add .W64 (.bin .mul .W64 (.bin .add .W64 (.var 22) (.bin .mul .W64 (.var 22) (.lit 2))) (.lit 8)) (.lit 18446744073709551608)) by decide +kernel)).trans ?_
      rounds := tw (v := .bin .sub .W64 (.bin .add .W64 (.var 24) (.bin .and .W32 (.un .trunc .W32 (.var 22)) (.lit 1))) (.var 22)) (by decide +kernel) ?_
      values := ⟨hvl, Ag.es hvs (by rw [hvl]; exact f1.ag rfl (by decide))⟩
      pointLen := ⟨by rw [hNs]; exact hz, tmpl_reg hl (show wZ.S0.reg .rbx = some (.var 23) by decide +kernel)⟩
      pointCap := ⟨tw (v := .var 20) (by decide +kernel) (ofNat_word hc64), F.point.head.le, F.point.head.small⟩
      pointPtr := ⟨tw (v := .var 21) (by decide +kernel) rfl, F.point.head.ne, F.point.head.aligned⟩
      point := hes }⟩
    · show BinOp.add.apply .W64 (BinOp.mul.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 N) (BinOp.mul.apply .W64 (BitVec.ofNat 64 N) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 18446744073709551608) = _
      rw [hNs]
      simp only [add64, mul64, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    · show (BinOp.sub.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 g.D) (BinOp.and.apply .W32 (UnOp.trunc.apply .W32 (BitVec.ofNat 64 N)) (BitVec.ofNat 64 1))) (BitVec.ofNat 64 N)).toNat = _
      rw [Begin.and32 (by omega) (by decide), add64, ← BitVec.ofNat_add, Begin.sub_ofNat (by omega), hNs, Nat.and_one_is_mod, ofNat_word (by omega)]
  · have hN0 : N = 0 := by
      have := zero64 hn64 (t := true) (by simpa using e)
      exact of_decide_eq_true this.symm
    subst hN0
    have hj : (g.D + 1) / 2 = j + 1 := by
      have h3 : (g.D + 1) / 2 ≤ j + 1 := (leftAt_eq_zero g.D).mp hNs
      have h4 : ¬ (g.D + 1) / 2 ≤ j := fun h ↦ by have := (leftAt_eq_zero g.D).mpr h; omega
      omega
    rw [ite_eq_left (by omega)]
    refine ⟨hl.2.2, ⟨vs, z⟩, sp, bytes, σ', lines, setProof B pv, b, ⟨by rw [hj]; exact hst, bt.kept, bt.rbp, bt.fixed, bt.trees, bt.transcript, ⟨hvl, Ag.es hvs (by rw [hvl]; exact f1.ag rfl (by decide))⟩,
      tmpl_reg hl (show wZ.S1.reg .rax = some (.var 20) by decide +kernel), tmpl_reg hl (show wZ.S1.reg .r15 = some (.var 21) by decide +kernel),
      ⟨f1.word rfl (by decide) (F.len rfl), F.point.head.le, F.point.head.small, F.point.head.ne, F.point.head.aligned⟩, hes⟩⟩

end

/-- **The children of a step of two levels**: from the end of its rounds to the head of the next step, or to the walk's end where no level is left. It is the part `Parts.children`. -/
public theorem children_part [Host] {rt : Runtime} {S Sr Sx : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 : MachineData} {k : Nat}
    (hC : ProductsCall rt S σ T pool wp tb cell sc g m0) (hp : Placed productsCode k) (hadd : AddScalarAbort rt Sx) (hSx : addScalarStack Sx + 3184 ≤ S) (hD : DuplexSpec) (hDS : duplexStack + 3184 ≤ S) (hmal : MallocSpec rt Sr)
    (hfree : FreeSpec rt Sr) (hcpy : MemcpySpec rt Sr) (hres : ReserveStopFor AllocAbort coreReserveSym 24 8 rt Sr) (hSr : Sr + 3184 ≤ S) (j : Nat) :
    Part k 2689 (Child rt S σ T pool wp tb cell sc g m0 j)
      fun st ↦ if leftAt g.D j = 2 then At k 1358 (Done rt S σ T pool wp tb cell sc g m0) st else At k 1457 (Step rt S σ T pool wp tb cell sc g m0 (j + 1)) st := by
  rintro m ⟨x, sp, bytes, σ1, lines, B, P, R, L, ls, h⟩
  have hs := h.step
  have H := home_of hC (by omega)
  have hD60 := Begin.depth_lt H hC
  have hps := hC.pre.2.2.2.2.2.2.2.2.1
  have hrc : RcAt m0.dmem := hps.2.2
  have hT := hC.pre.2.2.2.2.2.2.2.2.2.1.1
  have hsz := fun t ↦ (hC.pre.2.2.2.2.2.1 t).2.1
  have hlv := ProverAsm.Transcript.X64Tier.ProverStateAt.live hps.1
  have hop : ∀ b ∈ openBlocks g.ps.heap, b ∈ σ.live := fun b hb ↦ hlv b (by unfold TranscriptTier.PsHeap.blocks; rw [List.append_assoc]; exact List.mem_append_right _ hb)
  have Rr := ro_of hC ⟨hC.constants.1, hC.constants.2.1⟩
  have Rc : RoAt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) m0 [(TranscriptTier.rcAddr, TranscriptTier.rcSize)] := Rr.sub fun r hr ↦ List.mem_append_left _ (List.mem_append_right _ hr)
  have hrod : (".LCPI384_6", reduceNibbles) ∈ productsRodata := by decide +kernel
  have Rt : RoAt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) m0 (tableRegions [(".LCPI384_6", reduceNibbles)]) := Rr.sub fun r hr ↦ List.mem_append_right _ (by
    rw [List.mem_singleton.mp hr]; exact List.mem_map.mpr ⟨_, hrod, rfl⟩)
  have hT6 : TablesAt m0 S [(".LCPI384_6", reduceNibbles)] := fun t ht ↦ by rw [List.mem_singleton.mp ht]; exact hT _ hrod
  have hle := left_le g.D j
  have h2 := hs.two
  have hlt : bytes.length < 2 ^ 30 := Round.bytes_bound hsz (by omega) (by unfold stepHeight; rw [ite_eq_right (by omega)]) (by omega) hs.state
  have hpf := hC.proof
  -- the blocks
  let lay := (List.finRange 3).flatMap fun t ↦ (L t).blocks
  let l1 := treesOf B g
  have hk : KeptAt rt S σ T pool wp tb cell sc (depth m0) (taken g) (g.regions m0) m0 σ1 lines (l1 ++ B.proof.block 1 ++ (P.block 24 ++ (R.block 24 ++ lay))) m := by
    have := (kept_body H).mp hs.walking.kept
    rwa [show B.blocks g ++ (P.block 24 ++ R.block 24 ++ (List.finRange 3).flatMap fun t ↦ (L t).blocks) = l1 ++ B.proof.block 1 ++ (P.block 24 ++ (R.block 24 ++ lay)) from congrArg _ (List.append_assoc _ _ _)] at this
  have P0 : Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 .rdx) g.ps turnL (l1 ++ (P.block 24 ++ (R.block 24 ++ lay))) m lines (depth m0) l1 (P.block 24 ++ (R.block 24 ++ lay)) σ1 B.proof sp bytes m :=
    Path.start hk hs.walking.transcript fun _ h ↦ h
  have lin : ∀ t, ∀ b ∈ (L t).blocks, b ∈ lay := fun t b hb ↦ List.mem_flatMap.mpr ⟨t, List.mem_finRange t, hb⟩
  have l0 : ∀ t, ∀ b ∈ (L t).blocks, b ∈ P.block 24 ++ (R.block 24 ++ lay) := fun t b hb ↦ List.mem_append_right _ (List.mem_append_right _ (lin t b hb))
  have trees := hs.trees
  simp only [Nat.sub_self] at trees
  have rows : ∀ t : Fin 3, ∀ (st' : MachineState) σ'' pv' sp' bytes', Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 .rdx) g.ps turnL (l1 ++ (P.block 24 ++ (R.block 24 ++ lay))) m lines (depth m0) l1
      (P.block 24 ++ (R.block 24 ++ lay)) σ'' pv' sp' bytes' st'.data → RowAt S m0 (1808 + 104 * t.val) (L t).vp (ProverAsm.Model.Gkr.tbl x.fold t) st'.data := fun t st' σ'' pv' sp' bytes' P' ↦ by
    have a : Ag m.dmem st'.data.dmem (gf m0 (1808 + 104 * t.val)) 104 := P'.frame.ag (by have := t.isLt; clear * - this; interval_cases t.val <;> decide) (by omega)
    exact row_of H P'.kept ((trees t).keep a P'.own fun b hb ↦ List.mem_append_right _ (l0 t b hb)) (h.rows t).1 fun b hb ↦ List.mem_append_right _ (l0 t b hb)
  have rowb : ∀ (pv : VecHdr) (t : Fin 3), ∃ b ∈ l1 ++ pv.block 1 ++ (P.block 24 ++ (R.block 24 ++ lay)), ∀ q, InRange (L t).vp 96 q → InRange b.1 b.2 q := fun pv t ↦ by
    obtain ⟨b1, b2⟩ := row_block (trees t) (h.rows t).1
    exact ⟨_, List.mem_append_right _ (l0 t _ b1), fun q hq ↦ Nat.lt_of_lt_of_le hq (by omega)⟩
  refine send_rows H hp hadd hSx Rc hrc (R := fun st ↦ _ ∨ ProductsRefused k _ st) (fun _ h ↦ .inr h) P0 (fun t st' σ'' pv' sp' bytes' P' ↦ ⟨rows t st' σ'' pv' sp' bytes' P', P'.frame.word rfl (by decide) hs.walking.fixed.ps⟩)
    (by rw [List.length_append]; omega) rfl (Reaches.refl _) fun st1 σ2 pv1 hpc1 P1 bx1 hs1 ↦ ?_
  refine turns H hp Rt hT6 hD hDS Rc hrc P1 (fun t st' sp' P' ↦ rows t st' _ _ _ _ P') (rowb pv1) bx1 hpc1 hs1 fun st2 low spl high sph el eh hpc2 P2 el2 eh2 ev2 hs2 ↦ ?_
  have hrun := children_run (r := g.D - leftAt g.D j) hs.state (by omega) h2.2 (Nat.le_of_eq hs.point.1) (fun t ↦ (rows t ⟨m, Host.addrOf (k + 2689)⟩ _ _ _ _ P0).size) el eh
  have hPv := hs.point.2.1.keep (P2.frame.ag (o := 488) (n := 24) rfl (by decide))
  have P2' := (P2.wide (L' := pointL) rfl).less (hold' := l1 ++ (R.block 24 ++ lay)) fun b hb ↦ (List.mem_append.mp hb).elim (List.mem_append_left _) fun hb ↦ List.mem_append_right _ (List.mem_append_right _ hb)
  refine ask_point H hp hop hmal hSr P2' hpc2 hs2 (fun _ h ↦ .inr h) fun st3 σ3 q hpc3 hq0 hq8 P3 f3 ax3 hs3 ↦ ?_
  have hw := at_words (o := 488) (hPv.keep (f3.ag rfl (by decide)))
  refine old_point H hp hop hfree hSr P3 (fun _ h ↦ h) hw.1 hw.2.1 (Ag.es el2 (f3.ag (n := 24 * 1) rfl (by decide))) (Ag.es eh2 (f3.ag (n := 24 * 1) rfl (by decide))) ax3 hpc3 hs3 fun st4 σ4 hpc4 P4 f4 eq4 r15 hs4 ↦ ?_
  have hrl := hs.rs.1
  have hR : R.At m.dmem (gf m0 2184) x.rs.length := hrl.symm ▸ hs.rs.2.1
  have f34 : FrSame m0 [(488, 512)] st2.data.dmem st4.data.dmem := FrSame.into (fun _ _ _ ↦ rfl) (f3.into f4 rfl) rfl
  have hb2 : (Buf.mk q 2).block 24 = [(q, 48)] := rfl
  -- the rest, from the state with the next point's buffer complete
  have rest : ∀ (st5 : MachineState) σ5 (b : Buf), Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 .rdx) g.ps pointL (l1 ++ (R.block 24 ++ lay)) m lines (depth m0) l1 (b.block 24 ++ (R.block 24 ++ lay)) σ5 pv1 sph
      (bytes ++ (kids (ProverAsm.Model.Gkr.tbl x.fold)).flatMap E.toBytes) st5.data → PointDone m0 b (low :: high :: x.rs) st5.data → (R.cap = 0 ∧ st5.pc = Host.addrOf (k + 3031) ∨ R.cap ≠ 0 ∧ st5.pc = Host.addrOf (k + 3028) ∧ reg st5.data .rbx = R.ptr) →
      FrSame m0 [(488, 512)] st2.data.dmem st5.data.dmem → Reaches ⟨m, Host.addrOf (k + 2689)⟩ st5 →
      Eventually (step1 Host.exe) (fun st ↦ (if leftAt g.D j = 2 then At k 1358 (Done rt S σ T pool wp tb cell sc g m0) st else At k 1457 (Step rt S σ T pool wp tb cell sc g m0 (j + 1)) st) ∨
        ProductsRefused k ⟨m, Host.addrOf (k + 2689)⟩ st) st5 := fun st5 σ5 b P5 D5 hpc5 f5 hs5 ↦ by
    refine drop_rs H hp (hold' := l1) hop hfree hSr P5 D5 (fun _ h ↦ List.mem_append_left _ h) (fun _ h ↦ List.mem_append_left _ h) hpc5 hs5 fun st6 σ6 hpc6 P6 D6 f6 hs6 ↦ ?_
    rw [show lay = leftBlocks L 12 0 from layer_bufs L] at P6
    refine free_layers H hp hop hfree hSr (N := leftAt g.D j - 2) (fun u hu ↦ buf_words hs.trees hu) hs.left (fun _ h ↦ h) 12 0 σ6 st6 rfl P6 ⟨D6, fun h ↦ absurd rfl h, fun h ↦ by cases h⟩ hpc6 hs6 fun st7 σ7 hpc7 P7 F7 f7 hs7 ↦ ?_
    refine (finish H hp hD60 (by omega) h2.2 ?_ hs.walking.toBetween hs.walking.r13 hrun rfl (Ag.es ev2 (((f5.into f6 rfl : FrSame m0 [(488, 512)] _ _).trans f7).ag (o := 2944) (n := 24 * 3) rfl (by decide))) P7 F7 hpc7 hs7).mono fun _ ↦ .inl
    simp only [List.length_cons]
    omega
  refine new_head H hp P4 hq0 hq8 eq4 r15 hR (by omega) hpc4 hs4 (fun st5 h0 hpc5 bx5 r14 P5 D5 f5 hs5 ↦ ?_) fun st5 h0 hpc5 P5 D5 f5 hs5 ↦ ?_
  · refine extend H hp hres hcpy hSr hop P5 D5 hR hs.rs.2.2.1 h0 (by omega) bx5 r14 hpc5 hs5 (fun _ h ↦ .inr h) fun st6 σ6 b hpc6 P6 D6 f6 hs6 ↦ ?_
    exact rest st6 σ6 b P6 D6 hpc6 ((f34.into f5 rfl).into f6 rfl) hs6
  · refine rest st5 σ4 ⟨q, 2⟩ P5 ?_ hpc5 (f34.into f5 rfl) hs5
    rw [List.length_eq_zero_iff.mp h0]
    exact D5

#guard_axioms children_part

end ProverAsm.Bus.X64.Products.Children
