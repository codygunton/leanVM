module

public import ProverAsm.Bus.X64.Products.Frame
public import ProverAsm.Runtime.X64.ReserveFs
public import ProverX64V3Clmul.Runtime.AllocAbort
import ProverAsm.Bus.X64.Products.One.Nodes
import all ProverAsm.Bus.X64.Products.One.Nodes
import ProverAsm.Bus.X64.Products.One.Walks
import all ProverAsm.Bus.X64.Products.One.Walks
import ProverAsm.Bus.X64.Products.One.Model
import ProverAsm.Bus.X64.Products.Children.FoldWalks
import all ProverAsm.Bus.X64.Products.Children.FoldWalks
import ProverAsm.Bus.X64.Products.Children.Point
import all ProverAsm.Bus.X64.Products.Children.Point
import ProverAsm.Bus.X64.Products.Push.Cuts
import ProverAsm.Bus.X64.Products.Round.Bytes
import ProverAsm.Bus.X64.Products.Roots.Proof
import all ProverAsm.Bus.X64.Products.Roots.Proof
import ProverAsm.Bus.X64.Products.Begin.Copy
import all ProverAsm.Bus.X64.Products.Begin.Copy
import ProverAsm.Bus.X64.Products.Begin.Entry
import all ProverAsm.Bus.X64.Products.Begin.Entry
import ProverAsm.Bus.X64.Products.Keep
import ProverAsm.Bus.X64.Products.Scalars
import ProverAsm.Model.Gkr.Products.Build
import ProverAsm.Model.Gkr.Products.Levels
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Runtime.Fragment
import ProverAsm.Runtime.Bytes
import ProverAsm.Transcript.X64Tier.Common
import NativeProver.Transcript.Bytes
import ProverAsm.Heavy

/-!
# A step of one level (1457 to the next step or the walk's end)

- `values`: the challenge, the three values, and the next point's buffer. `put`: the challenge goes there, and the old point's buffer is freed. `next`: the head of the next step, or the walk's end.
- `one_part`: the part `Parts.one`. Its one other end is a refused allocation: of the proof's growth or of the next point's buffer.
-/

namespace ProverAsm.Bus.X64.Products.One

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Frame
open ProverAsm.Statement.Transcript ProverAsm.Bus.X64.Products.Roots ProverAsm.Bus.X64.Products.Push
open ProverAsm.Statement.TranscriptTier (DuplexSpec duplexStack rcSize RcAt VecHdr)
open ProverAsm.Runtime.X64.ReserveFs (ReserveFull)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk xor64)
open ProverAsm.Bus.X64.Products.Begin (eq64 add64 ofNat_word)
open ProverAsm.Bus.X64.Products.Children (wordS zero64 and_self64)
open ProverAsm.Bus.X64.Products.FoldWord (foldOk foldOk_eval interp_limb)
open ProverAsm.Model.Gkr (interp)
open ProverX64V3Clmul.Bus.GkrProveProductsWith (jumpTargets)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

/-- The leaf has the three values: each is the fold of a tree's two nodes at the challenge. -/
def valuesOk (S : SState) : Bool := (List.range 3).all fun t ↦ (List.range 3).all fun m ↦ match wordS S (2952 + 24 * t + 8 * m) with
  | some v => foldOk v (30 + 6 * t + m) m (fun i ↦ .var (20 + i)) (diffS t)
  | none => false

/-- A word of the frame's region at a leaf. -/
theorem wordS_at [Kraken.Labels] {env : Env} {S : SState} {d : MachineData} (hm : Match env S d) {o : Nat} {v : Sym} (h : wordS S o = some v) {b : BitVec 64} {n : Nat} (hb : env.regions[0]? = some (b, n)) (hn : o + 8 ≤ n) :
    WordAt d.dmem (b + BitVec.ofNat 64 o) 8 (v.eval env).toNat := by
  unfold wordS at h
  split at h
  · rename_i v' hv'
    split at h
    · rename_i hall
      cases h
      refine wordAt_of_digits (BitVec.isLt _) fun i hi ↦ ?_
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, hm.mem 0 b n hb _ (by omega)]
      unfold memByte
      rw [beq_iff_eq.mp (List.all_eq_true.mp hall i (List.mem_range.mpr hi))]
      show some (Sym.byteOf _ i) = _
      unfold Sym.byteOf
      rw [Nat.pow_mul]
    · cases h
  · cases h

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 h0 : MachineData} {k : Nat} {s0 st : MachineState}
  {lines : Nat → BitVec 64 × Nat} {R : MachineState → Prop} {l2 : List (BitVec 64 × Nat)} {pv : VecHdr} {sp : Sponge} {bytes : List UInt8} {B : Bufs} {nd : Nat → E} {x : BitVec 64}

local notation "Path'" => Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 Reg64.rdx) g.ps stepL (treesOf B g) h0 lines
local notation "Home'" => Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0

/-- The three values at the challenge `c`. -/
def vals (nd : Nat → E) (c : E) : List E := [interp (nd 0) (nd 1) c, interp (nd 2) (nd 3) c, interp (nd 4) (nd 5) c]

section
variable (H : Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0) (hp : Placed productsCode k)
include H hp

set_option maxHeartbeats 1000000 in
/-- **The challenge is drawn, the values are computed and the next point's buffer is asked** (1794 to 1981), or its allocation is refused. -/
theorem values (hD : DuplexSpec) (hDS : duplexStack + 3184 ≤ S) (Rc : RoAt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) m0 [(ProverAsm.Statement.TranscriptTier.rcAddr, rcSize)]) (hrc : RcAt m0.dmem)
    (Rt : RoAt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) m0 (tableRegions [(".LCPI384_6", reduceNibbles)])) (hT : TablesAt m0 S [(".LCPI384_6", reduceNibbles)]) (hga : GotApart (Kraken.label! ".LCPI384_6").toBitVec 16)
    (hop : ∀ b ∈ openBlocks g.ps.heap, b ∈ σ.live) (hmal : MallocSpec rt Sr) (hSr : Sr + 3184 ≤ S) (P : Path' (depth m0) (treesOf B g) l2 σ' pv sp bytes st.data) (W : NodesAt m0 nd allWs st.data.dmem) (G : Between6 nd x st.data)
    (hcx : reg st.data .rcx = reg m0 .rdx) (hpc : st.pc = Host.addrOf (k + 1794)) (hs : Reaches s0 st) (stop : ∀ st', ProductsRefused k s0 st' → R st')
    (cont : ∀ st' σ'' q c sp', sampled sp = (c, sp') → st'.pc = Host.addrOf (k + 1981) → q ≠ 0 → q.toNat % 8 = 0 → Path' (depth m0) (treesOf B g) ((q, 24) :: l2) σ'' pv sp' bytes st'.data → EsAt st'.data.dmem (gf m0 672) [c] →
      EsAt st'.data.dmem (gf m0 2944) (vals nd c) → FrSame m0 [(672, 696), (2944, 3016)] st.data.dmem st'.data.dmem → reg st'.data .rax = q → reg st'.data .r12 = x → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have base1 : ∀ {d : MachineData}, (Sym.ptr 1 0).eval (atDraw2.envAt k (ghosts m0 [reg m0 .rdx]) d) = reg m0 .rdx := fun {d} ↦ by
    show Env.base _ 1 + BitVec.ofInt 64 0 = _
    rw [base_at (A := atDraw2) (i := 0) (r := (reg m0 .rdx, 8)) rfl rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  refine P.draw H (psIn g m0) hD hDS Rc hrc hp (xs := [(.rcx, .ptr 1 0)]) (ws := []) (vs := []) (o := 672) (by decide) wDraw2 (keep := [.rbx, .r12, .r14, .r15]) (by decide +kernel) rfl hpc
    (fun p hp' ↦ by rw [List.mem_singleton.mp hp']; exact hcx.trans base1.symm) (fun _ h ↦ by cases h) hs fun st1 hpc1 P1 e1 f1 r1 hs1 ↦ ?_
  have W1 := W.keep f1 (by decide +kernel)
  generalize hc1 : sampled sp = c1 at *
  obtain ⟨c, sp'⟩ := c1
  have a1 := fun m hm ↦ es_frame e1 (e := 0) (m := m) (Nat.zero_lt_succ 0) hm
  obtain ⟨sa, al, tw⟩ := table_seen H P1.kept Rt hT
  have hsy : "malloc" ∈ runtimeSyms := by decide +kernel
  have sg := got_seen H P1.kept hsy
  let a : BitVec 64 := (Kraken.label! ".LCPI384_6").toBitVec
  let vs : List (BitVec 64) := [a, gotAddr "malloc", lwk 0 c, lwk 1 c, lwk 2 c, 0, 0, 0, 0, 0, 0, 0] ++ (List.range 18).map fun j ↦ lwk (j % 3) (nd (j / 3))
  have v1 : ∀ i < 3, ghosts m0 vs (20 + i) = lwk i c := fun i hi ↦ by interval_cases i <;> rfl
  have v2 : ∀ e < 6, ∀ m < 3, ghosts m0 vs (30 + 3 * e + m) = lwk m (nd e) := fun e he m hm ↦ by interval_cases e <;> interval_cases m <;> rfl
  have nS : ∀ e < 6, ∀ m < 3, (nodeS e m).eval (atFold.envAt k (ghosts m0 vs) st1.data) = lwk m (nd e) := v2
  have v3 : ∀ i < 3, (Sym.var (20 + i)).eval (atFold.envAt k (ghosts m0 vs) st1.data) = lwk i c := v1
  have hrs : atFold.regions (ghosts m0 vs) = frameReg m0 :: [(a, 16), (gotAddr "malloc", 8)] := rfl
  have b1 : (atFold.envAt k (ghosts m0 vs) st1.data).base 1 = a := base_at (i := 0) hrs rfl
  have b2 : (atFold.envAt k (ghosts m0 vs) st1.data).base 2 = gotAddr "malloc" := base_at (i := 1) hrs rfl
  have hap : Apart a 16 (gotAddr "malloc") 8 := ProverAsm.Runtime.Fragment.apart_of_disjoint (Nat.succ_pos _) (Nat.succ_pos _) sa.noWrap sg.noWrap fun q h1 h2 ↦ by
    have := hga "malloc" hsy (q - gotAddr "malloc").toNat h2
    rw [eq_add_off] at this
    exact this h1
  refine P1.run H (psIn g m0) hp wFold hrs (fun r hr ↦ ?_) (List.pairwise_pair.mpr hap) hpc1 (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun q hq ↦ ?_) (fun _ h ↦ by cases h)
    (fun _ h ↦ by cases h) (fun q hq ↦ ?_) ⟨rfl, trivial⟩ hs1 ⟨⟨0, [(2944, 3016)], depth m0 + 8, by decide +kernel, by omega, fun st2 hl hs2 P2 f2 _ ↦ ?_⟩, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    exacts [sa, sg]
  · simp only [atFold, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl
    · exact (P1.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm
    · exact ((r1 .rbx (.head _)).trans G.rbx).trans (v2 1 (by decide) 0 (by decide)).symm
    · exact ((r1 .r14 (.tail _ (.tail _ (.head _)))).trans G.r14).trans (v2 1 (by decide) 1 (by decide)).symm
    · exact ((r1 .r15 (.tail _ (.tail _ (.tail _ (.head _))))).trans G.r15).trans (v2 3 (by decide) 1 (by decide)).symm
  · rcases List.mem_append.mp hw' with hw' | hw'
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [b1]; exact tw 0 (by decide)
      · rw [b1]; exact tw 1 (by decide)
      · rw [b2, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact got_label P1.kept hsy
      · exact frame_in H hrs (.of (a1 0 (by decide)) rfl)
      · exact frame_in H hrs (.of (a1 1 (by decide)) rfl)
      · exact frame_in H hrs (.of (a1 2 (by decide)) rfl)
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'
      have hb : w.2.1 < 6 ∧ w.2.2 < 3 := (by decide +kernel : ∀ w ∈ allWs, w.2.1 < 6 ∧ w.2.2 < 3) w hw
      refine frame_in H hrs ?_
      rw [nS _ hb.1 _ hb.2]
      exact W1 w hw
  · simp only [atFold, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    exacts [b1, b2]
  · rcases List.mem_cons.mp hq with rfl | hq
    · show (BinOp.apply .and .W64 ((atFold.envAt k (ghosts m0 vs) st1.data).base 1 + BitVec.ofInt 64 0) (BitVec.ofNat 64 (16 - 1))).toNat < 1
      rw [b1]
      exact and_mask_lt (n := 4) (by decide) al
    · exact bounds_ok H hrs (bs := [(672, 16), (384, 16), (352, 16), (576, 16), (2992, 16)]) (by decide) q hq
  have hvl : EsAt st2.data.dmem (gf m0 2944) (vals nd c) := frame_es H (Nat.le_of_ble_eq_true rfl) fun t ht m hm ↦ by
    have ht : t < 3 := ht
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp (show valuesOk wFold.S0 = true by decide +kernel) t (List.mem_range.mpr ht)) m (List.mem_range.mpr hm)
    split at h1
    · rename_i v hv
      have e := foldOk_eval (env := atFold.envAt k (ghosts m0 vs) st1.data) h1
      have l0 : (atFold.envAt k (ghosts m0 vs) st1.data).vars (30 + 6 * t + m) = lwk m (nd (2 * t)) := by
        have := v2 (2 * t) (by omega) m hm
        rwa [show 30 + 3 * (2 * t) + m = 30 + 6 * t + m by omega] at this
      rw [l0, interp_limb (Y := fun i ↦ .var (20 + i)) (D := diffS t) (hi := nd (2 * t + 1)) (y := c) hm v3 fun i hi ↦ by
        show BinOp.apply .xor .W64 ((nodeS (2 * t) i).eval _) ((nodeS (2 * t + 1) i).eval _) = _
        rw [xor64, nS (2 * t) (by omega) i hi, nS (2 * t + 1) (by omega) i hi]] at e
      have w := wordS_at hl.1 hv (show (atFold.regions (ghosts m0 vs))[0]? = some (frameReg m0) from rfl) (show 2952 + 24 * t + 8 * m + 8 ≤ 3080 by omega)
      rw [show 2952 + 24 * t + 8 * m = 2944 + (24 * t + 8 * m) + 8 by omega, H.slot, e] at w
      have e3 : (vals nd c).getD t 0 = interp (nd (2 * t)) (nd (2 * t + 1)) c := by interval_cases t <;> rfl
      rw [e3]; exact w
    · cases h1
  have r122 : reg st2.data .r12 = x := ((tmpl_reg hl (show wFold.S0.reg .r12 = some (.reg .r12) by decide +kernel)).trans (r1 .r12 (.tail _ (.head _)))).trans G.r12
  refine malloc_step H hmal hSr P2.kept hl.2.2.1 (n := 24) (by rw [tmpl_reg hl (show wFold.S0.reg .rdi = some (.lit 24) by decide +kernel)]; rfl) (by decide) hs2 fun st3 σ3 own' hc hk ha ↦ ?_
  have hpc3 := ha.pc.trans hl.2.2.2
  have hrs2 : atGot.regions (ghosts m0 [0, reg st3.data .rax]) = frameReg m0 :: [] := rfl
  rcases hc with ⟨hx, rfl, why⟩ | ⟨hx, hal, rfl⟩
  · refine tmpl_walk H hk hp wGot hrs2 (fun _ hr ↦ by cases hr) .nil hpc3 (fun p hp' ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
      (fun _ h ↦ by cases h) ⟨rfl, trivial, trivial⟩ (Reaches.refl _) ⟨fun st4 hl3 hr3 ↦ .done _ (stop _ ?_), fun st4 hl3 _ ↦ ?_, trivial⟩
    · simp only [atGot, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl
      · exact (hk.rsp.trans H.gf0.symm).trans (frame_ptr H hrs2 0).symm
      · rfl
    · refine lib_stop (i := 1978) (l := "malloc@GOTPCREL") (by decide +kernel) rfl ?_ (.inr ⟨hl3.2.2.1, why⟩)
      rw [← hl.2.2.2]
      exact ha.answered _ hx _ hr3
    · have := eq64 (show CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (reg st3.data .rax) (reg st3.data .rax)) (BitVec.ofNat 64 0) = false from hl3.2.1.1)
      rw [and_self64, hx] at this
      exact absurd this (by decide)
  · have hperm : (treesOf B g ++ pv.block 1 ++ ((reg st3.data .rax, 24) :: l2)).Perm ((reg st3.data .rax, 24) :: (treesOf B g ++ pv.block 1 ++ l2)) := List.perm_middle
    have T3 := tr_after H (psIn g m0) hop P2.tr hk ha fun b hb ↦ ⟨List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ hb)), List.mem_append_left _ (List.mem_append_right _ hb)⟩
    have P3 : Path' (depth m0) (treesOf B g) ((reg st3.data .rax, 24) :: l2) σ3 pv sp' bytes st3.data := P2.after (hk.perm hperm) ha rfl (fun _ h ↦ h) (fun b hb ↦ P2.mem hb) (fun b hb ↦ List.mem_append_left _ hb) T3
    refine P3.run H (psIn g m0) hp wGot hrs2 (fun _ hr ↦ by cases hr) .nil hpc3 (fun p hp' ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
      (fun _ h ↦ by cases h) ⟨rfl, trivial, trivial⟩ ha.reach ⟨⟨0, [(496, 504)], depth m0 + 8, ?_, by omega, fun st4 hl3 _ _ _ _ ↦ ?_⟩, ⟨8, [], depth m0, by decide +kernel, by omega, fun st4 hl3 hs3 P4 f3 _ ↦ ?_⟩, trivial⟩
    · simp only [atGot, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl
      · exact (hk.rsp.trans H.gf0.symm).trans (frame_ptr H hrs2 0).symm
      · rfl
    · decide +kernel
    · have := eq64 (show CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (reg st3.data .rax) (reg st3.data .rax)) (BitVec.ofNat 64 0) = true from hl3.2.1.1)
      rw [and_self64] at this
      exact absurd (of_decide_eq_true this.symm) hx
    · have f34 := ha.frame.into f3 rfl
      exact cont st4 σ3 _ c sp' rfl hl3.2.2 hx (hal 3 (by decide) (by decide)) P4 (Ag.es e1 ((f2.trans f34).ag (n := 24 * 1) rfl (by decide))) (Ag.es hvl (f34.ag (n := 24 * 3) rfl (by decide))) ((f1.trans f2).trans f34)
        (tmpl_reg hl3 (show wGot.S1.reg .rax = some (.var 19) by decide +kernel)) ((tmpl_reg hl3 (show wGot.S1.reg .r12 = some (.reg .r12) by decide +kernel)).trans ((ha.regs .r12 rfl).trans r122)) hs3

/-- **The challenge goes to the new buffer, and the old point's is freed** (1981 to 1447). -/
theorem put (hop : ∀ b ∈ openBlocks g.ps.heap, b ∈ σ.live) (hfree : FreeSpec rt Sr) (hSr : Sr + 3184 ≤ S) {q : BitVec 64} {b : Buf} {c : E} (P : Path' (depth m0) (treesOf B g) ((q, 24) :: b.block 24) σ' pv sp bytes st.data)
    (hcap : FW m0 st.data 80 b.cap) (hptr : FW m0 st.data 32 b.ptr.toNat) (he : EsAt st.data.dmem (gf m0 672) [c]) (hax : reg st.data .rax = q) (h12 : reg st.data .r12 = x) (hpc : st.pc = Host.addrOf (k + 1981)) (hs : Reaches s0 st)
    (cont : ∀ st' σ'', st'.pc = Host.addrOf (k + 1447) → Path' (depth m0) (treesOf B g) [(q, 24)] σ'' pv sp bytes st'.data → FrSame m0 [] st.data.dmem st'.data.dmem → EsAt st'.data.dmem q [c] →
      reg st'.data .r15 = q → reg st'.data .r12 = x → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hsy : "free" ∈ runtimeSyms := by decide +kernel
  have hN : b.cap < 2 ^ 64 := hcap.2 ▸ wordOf_lt_pow _ _ 8
  have hcm : (q, 24) ∈ treesOf B g ++ ((q, 24) :: b.block 24) := List.mem_append_right _ List.mem_cons_self
  have hcm' : (q, 24) ∈ treesOf B g ++ pv.block 1 ++ ((q, 24) :: b.block 24) := List.mem_append_right _ List.mem_cons_self
  have hnd1 := List.nodup_cons.mp ((List.perm_middle (l₁ := treesOf B g ++ pv.block 1)).nodup_iff.mp (own_nodup P.kept))
  have hcn : (q, 24) ∉ treesOf B g := fun hx ↦ hnd1.1 (List.mem_append_left _ (List.mem_append_left _ hx))
  have a1 := fun m hm ↦ es_frame he (e := 0) (m := m) (Nat.zero_lt_succ 0) hm
  let vs : List (BitVec 64) := [q, gotAddr "free", lwk 0 c, lwk 1 c, lwk 2 c, BitVec.ofNat 64 b.cap, b.ptr]
  have hrs : atPut.regions (ghosts m0 vs) = frameReg m0 :: [(q, 24), (gotAddr "free", 8)] := rfl
  have b1 : (atPut.envAt k (ghosts m0 vs) st.data).base 1 = q := base_at (i := 0) hrs rfl
  have b2 : (atPut.envAt k (ghosts m0 vs) st.data).base 2 = gotAddr "free" := base_at (i := 1) hrs rfl
  have p0 : (Sym.ptr 1 0).eval (atPut.envAt k (ghosts m0 vs) st.data) = q := by
    show Env.base _ 1 + BitVec.ofInt 64 0 = _
    rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have sq := own_seen H P.kept hcm'
  have hseen : ∀ r ∈ [(q, 24), (gotAddr "free", 8)], Seen S m0 st.data.dmem r := fun r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    exacts [sq, got_seen H P.kept hsy]
  have hpw : [(q, 24), (gotAddr "free", 8)].Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := List.pairwise_pair.mpr (by have := got_own P.kept hsy hcm'; unfold Apart at this ⊢; simp only at this ⊢; omega)
  have hlim : ∀ p ∈ [(0, 0, 8), (1, 0, 24)], (p.1 = 0 ∧ p.2.2 ≤ frameSize) ∨ (p.1 ≠ 0 ∧ ∀ b' n, (atPut.regions (ghosts m0 vs))[p.1]? = some (b', n) → p.2.2 ≤ n ∧ ∀ x, InRange b' n x → InRange q 24 x) := fun p hp' ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact .inl ⟨rfl, by decide⟩
    · refine .inr ⟨by decide, fun b' n hb ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (q, 24) = some (b', n) from hb))
      exact ⟨le_rfl, fun _ h ↦ h⟩
  have val : ∀ {lf : Leaf} {st1 : MachineState}, lf.Holds (atPut.envAt k (ghosts m0 vs) st.data) k st1 → ((List.range 3).all fun i ↦ hasWord atPut lf.S 1 (8 * i) (.var (20 + i))) = true → EsAt st1.data.dmem q [c] := fun {lf st1} hl hw ↦ by
    refine esAt_of_words sq.noWrap fun e he m hm ↦ ?_
    have he : e = 0 := Nat.lt_one_iff.mp he
    subst he
    have := leaf_word hl.1 (List.all_eq_true.mp hw m (List.mem_range.mpr hm)) (show (atPut.regions (ghosts m0 vs))[1]? = some (q, 24) from rfl)
    rw [Nat.mul_zero, Nat.zero_add]
    interval_cases m <;> exact this
  refine tmpl_walk H P.kept hp wPut hrs hseen hpw hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun p hp' ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (bounds_ok H hrs (bs := [(672, 16)]) (by decide)) ⟨trivial, rfl, trivial⟩ hs
    ⟨fun st1 hl hs1 ↦ ?_, fun st1 hl hs1 ↦ ?_, trivial⟩
  · simp only [atPut, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact (P.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm
    · exact hax.trans p0.symm
  · simp only [atPut, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [b2, BitVec.add_zero]; exact got_label P.kept hsy
    · exact frame_in H hrs (.of (a1 0 (by decide)) rfl)
    · exact frame_in H hrs (.of (a1 1 (by decide)) rfl)
    · exact frame_in H hrs (.of (a1 2 (by decide)) rfl)
    · exact frame_in H hrs (.ofNat hcap)
    · exact frame_in H hrs (.of hptr rfl)
  · rw [List.mem_singleton.mp hp']; exact b2
  · have hb : b.block 24 = [] := by rw [Buf.block, ite_eq_left (of_decide_eq_true (zero64 hN hl.2.1.1).symm)]
    obtain ⟨P1, f1, -⟩ := P.leaf H (psIn g m0) hrs hseen hpw hl (show wPut.S0.reg .rsp = some (.ptr 0 (8 : Nat)) by decide +kernel) (f' := depth m0) (by omega) (show writesWithin wPut.S0 [(0, 0, 8), (1, 0, 24)] = true by decide +kernel)
      hcm hcn rfl hlim (by decide +kernel) (by decide +kernel)
    rw [hb] at P1
    exact cont st1 σ' hl.2.2 P1 (FrSame.into (fun _ _ _ ↦ rfl) f1 rfl) (val hl (by decide +kernel)) ((tmpl_reg hl (show wPut.S0.reg .r15 = some (.ptr 1 0) by decide +kernel)).trans p0)
      ((tmpl_reg hl (show wPut.S0.reg .r12 = some (.reg .r12) by decide +kernel)).trans h12) hs1
  · have hb : b.block 24 = [(b.ptr, 24 * b.cap)] := by rw [Buf.block, ite_eq_right (of_decide_eq_false (zero64 hN hl.2.1.1).symm)]
    obtain ⟨P1, f1, -⟩ := P.leaf H (psIn g m0) hrs hseen hpw hl (show wPut.S1.reg .rsp = some (.ptr 0 (0 : Nat)) by decide +kernel) (f' := depth m0 + 8) (by omega) (show writesWithin wPut.S1 [(0, 0, 8), (1, 0, 24)] = true by decide +kernel)
      hcm hcn rfl hlim (by decide +kernel) (by decide +kernel)
    rw [hb] at P1
    have P2 := P1.perm (List.Perm.swap (q, 24) (b.ptr, 24 * b.cap) [])
    refine P2.free_call H (psIn g m0) hfree hSr hl.2.2.1 (tmpl_reg hl (show wPut.S1.reg .rdi = some (.var 24) by decide +kernel)) (fun _ h ↦ h) (fun _ h ↦ List.mem_append_left _ h) hop hs1 fun st2 σ2 hpc2 P3 f2 o2 r2 hs2 ↦ ?_
    have r15 := (r2 .r15 rfl).trans ((tmpl_reg hl (show wPut.S1.reg .r15 = some (.ptr 1 0) by decide +kernel)).trans p0)
    have r12 := (r2 .r12 rfl).trans ((tmpl_reg hl (show wPut.S1.reg .r12 = some (.reg .r12) by decide +kernel)).trans h12)
    have v2 := Ag.es (val hl (by decide +kernel)) (o2.ag (b := (q, 24)) (List.mem_append_right _ List.mem_cons_self) le_rfl)
    have w128 : ByteWord st2.data.dmem (gf m0 128) 8 (BitVec.ofNat 64 (wordOf st2.data.dmem (gf m0 128) 8)) := .ofNat ⟨fun i hi ↦ P3.kept.stk_map H (by rw [← gf_add]; exact gf_slot H (by omega)), rfl⟩
    have hg : (atNext 1990).regions (ghosts m0 [0, 0, q, x, BitVec.ofNat 64 (wordOf st2.data.dmem (gf m0 128) 8)]) = frameReg m0 :: [] := rfl
    refine P3.run H (psIn g m0) hp wJump hg (fun _ h ↦ by cases h) .nil (hpc2.trans hl.2.2.2) (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
      ⟨trivial, trivial⟩ hs2 ⟨⟨8, [], depth m0, by decide +kernel, by omega, fun st3 hl3 hs3 P4 f3 s3 ↦ ?_⟩, trivial⟩
    · simp only [atNext, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl
      · exact (P3.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hg 0).symm
      · exact r15
      · exact r12
    · rw [List.mem_singleton.mp hw']; exact frame_in H hg w128
    · exact cont st3 σ2 hl3.2.2 P4 (((FrSame.into (L := []) (fun _ _ _ ↦ rfl) f1 rfl).into f2 rfl).into f3 rfl)
        (Ag.es v2 fun i hi ↦ s3 _ (P3.kept.own_stk H (b := (q, 24)) (List.mem_append_right _ List.mem_cons_self) (inRange_lt' hi)))
        (tmpl_reg hl3 (show wJump.S0.reg .r15 = some (.var 20) by decide +kernel)) (tmpl_reg hl3 (show wJump.S0.reg .r12 = some (.var 21) by decide +kernel)) hs3

/-- **The head of the next step, or the walk's end** (1447), from the state `h0` at the head of the first step. -/
theorem next (hD60 : g.D < 60) (hD : g.D % 2 = 1) {q : BitVec 64} {c : E} {vs : List E} {σ0 : RtState} {sp0 : Sponge} {bytes0 : List UInt8} (h1 : Between rt S σ T pool wp tb cell sc g m0 g.D l2 sp0 bytes0 σ0 lines B h0)
    (h13 : reg h0 .r13 = BitVec.ofNat 64 (2 ^ 59)) (h2880 : FW m0 h0 2880 1) (hst : transcriptRun (gkrAt (layersOf g 0) (layersOf g 1) (layersOf g 2) g.D 1) g.ps.sponge = some (⟨vs, [c]⟩, sp, bytes)) (hvl : vs.length = 3)
    (hvs : EsAt st.data.dmem (gf m0 2944) vs) (P : Path' (depth m0) (treesOf B g) [(q, 24)] σ' pv sp bytes st.data) (hq0 : q ≠ 0) (hq8 : q.toNat % 8 = 0) (hes : EsAt st.data.dmem q [c]) (h15 : reg st.data .r15 = q)
    (h12 : reg st.data .r12 = BitVec.ofNat 64 (24 * g.D - 8)) (h128 : FW m0 st.data 128 (g.D - 1)) (hpc : st.pc = Host.addrOf (k + 1447)) (hs : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st ↦ if g.D = 1 then At k 1358 (Done rt S σ T pool wp tb cell sc g m0) st else At k 1457 (Step rt S σ T pool wp tb cell sc g m0 1) st) st := by
  have hNs : leftAt g.D 1 = g.D - 1 := by show g.D - stepHeight g.D = _; rw [stepHeight, ite_eq_left hD]
  have hb : (Buf.mk q 1).block 24 = [(q, 24)] := rfl
  have tree := fun (u : Fin 3) ↦ (Roots.tree_mem (B := B) (g := g) u)
  let L := stepL ++ [(32, 40), (80, 88)]
  have core : ∀ {m' : MachineData}, Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 .rdx) g.ps L (treesOf B g) h0 lines (depth m0) (treesOf B g) [(q, 24)] σ' pv sp bytes m' →
      Between rt S σ T pool wp tb cell sc g m0 (g.D - 1) ((Buf.mk q 1).block 24) sp bytes σ' lines (setProof B pv) m' := fun {m'} P' ↦ by
    have fx := h1.fixed.keep P'.frame (by decide) P'.own fun x hx ↦ List.mem_append_left _ hx
    have en := h1.ends.keep P'.frame (by decide)
    have bt := fun u : Fin 3 ↦ (h1.trees u).keep (m' := m') (by
      have := (P'.frame.ag (o := 2624) (n := 72) (by decide) (by decide)).part (o := 24 * u.val) (k := 24) (by omega)
      rwa [off, ← gf_add] at this) P'.own (tree u)
    exact ⟨(kept_body H).mpr P'.kept, P'.rbp.trans h1.rbp, ⟨fx.ps, fx.inTask, fx.depth, fx.result, fx.runLen, fx.runPtr, fx.runs⟩, ⟨en.runBytes, en.runEnd, en.sponge, en.proof, en.rounds, en.error1, en.error2⟩,
      fun u ↦ ⟨(bt u).outer, fun i hi ↦ by obtain ⟨xs, x1, x2, x3⟩ := (bt u).levels i hi; exact ⟨xs, x1, x2, fun h ↦ x3 (by omega)⟩⟩, P'.tr⟩
  let gs : List (BitVec 64) := [0, 0, q, BitVec.ofNat 64 (24 * g.D - 8), BitVec.ofNat 64 (g.D - 1)]
  have hrs : (atNext 1447).regions (ghosts m0 gs) = frameReg m0 :: [] := rfl
  refine (P.wide (L' := L) (by decide)).run H (psIn g m0) hp wNext hrs (fun _ h ↦ by cases h) .nil hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
    ⟨trivial, trivial, trivial⟩ hs ⟨⟨8, [(32, 40), (80, 88)], depth m0, by decide +kernel, by omega, fun st1 hl hs1 P1 f1 s1 ↦ .done _ ?_⟩, ⟨8, [(32, 40), (80, 88)], depth m0, by decide +kernel, by omega, fun st1 hl hs1 P1 f1 s1 ↦ .done _ ?_⟩, trivial⟩
  · simp only [atNext, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · exact (P.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm
    · exact h15
    · exact h12
  · rw [List.mem_singleton.mp hw']; exact frame_in H hrs (.ofNat h128)
  all_goals
    have hes1 : EsAt st1.data.dmem q [c] := Ag.es hes fun i hi ↦ s1 _ (P.kept.own_stk H (b := (q, 24)) (List.mem_append_right _ List.mem_cons_self) (inRange_lt' hi))
    have e := zero64 (by omega) ((congrArg (fun w ↦ CmpOp.eq.apply .W64 w (BitVec.ofNat 64 0)) (and_self64 (BitVec.ofNat 64 (g.D - 1))).symm).trans hl.2.1.1)
    have bt := core P1
    have hv1 : EsAt st1.data.dmem (gf m0 2944) vs := Ag.es hvs (by rw [hvl]; exact f1.ag rfl (by decide))
    have w80 : FW m0 st1.data 80 1 := tmpl_word H hrs hl (o := 80) (v := .lit 1) (by decide +kernel)
  · have e := of_decide_eq_true e.symm
    have hj : (g.D + 1) / 2 = 1 := by omega
    rw [ite_eq_left (by omega)]
    exact ⟨hl.2.2, ⟨vs, [c]⟩, sp, bytes, σ', lines, setProof B pv, ⟨q, 1⟩, ⟨by rw [hj]; exact hst, bt.kept, bt.rbp, bt.fixed, fun u ↦ ⟨(bt.trees u).outer, fun i hi ↦ by
      obtain ⟨xs, x1, x2, x3⟩ := (bt.trees u).levels i hi; exact ⟨xs, x1, x2, fun h ↦ absurd h (Nat.not_lt_zero _)⟩⟩, bt.transcript, ⟨hvl, hv1⟩,
      tmpl_reg hl (show wNext.S0.reg .rax = some (.lit 1) by decide +kernel), tmpl_reg hl (show wNext.S0.reg .r15 = some (.var 20) by decide +kernel), ⟨w80, le_rfl, show 1 < 2 ^ 63 by decide, hq0, hq8⟩, hes1⟩⟩
  · have e := of_decide_eq_false e.symm
    rw [ite_eq_right (by omega)]
    refine ⟨hl.2.2, ⟨vs, [c]⟩, sp, bytes, σ', lines, setProof B pv, ⟨q, 1⟩, {
      state := hst
      more := by omega
      walking := ⟨by rw [hNs]; exact bt, P1.r13.trans h13⟩
      r14 := by rw [hNs]; exact tmpl_reg hl (show wNext.S0.reg .r14 = some (.var 22) by decide +kernel)
      r12 := (tmpl_reg hl (show wNext.S0.reg .r12 = some (.bin .add .W64 (.lit 18446744073709551592) (.var 21)) by decide +kernel)).trans ?_
      rounds := by rw [hNs, show g.D + (g.D - 1) % 2 - (g.D - 1) = 1 by omega]; exact P1.frame.word (by decide) (by decide) h2880
      values := ⟨hvl, hv1⟩
      pointLen := ⟨by rw [hNs]; show 1 = _; omega, tmpl_reg hl (show wNext.S0.reg .rbx = some (.lit 1) by decide +kernel)⟩
      pointCap := ⟨w80, le_rfl, show 1 < 2 ^ 63 by decide⟩
      pointPtr := ⟨tmpl_word H hrs hl (o := 32) (v := .var 20) (by decide +kernel), hq0, hq8⟩
      point := hes1 }⟩
    show BinOp.add.apply .W64 (BitVec.ofNat 64 18446744073709551592) (BitVec.ofNat 64 (24 * g.D - 8)) = _
    rw [hNs, add64, ← BitVec.ofNat_add]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega

end

end

end ProverAsm.Bus.X64.Products.One
