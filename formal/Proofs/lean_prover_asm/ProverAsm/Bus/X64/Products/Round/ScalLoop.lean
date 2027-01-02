module

public import ProverAsm.Bus.X64.Products.Round.ScalSteps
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
# The fold of a tree below 1024 rows: the loop over the tasks (6686 to 7028)

`task_loop`: the rows of all tasks are in the new block, and the sum of their messages is in the frame.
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

/-- **The gathered message** is `f`. -/
def Gath (m0 m : MachineData) (f : Msg) : Prop := ∀ i < 12, FW m0 m (accOff.getD i 0) (msgW f i).toNat

/-- The ranges that the loop writes. -/
def loopL : List (Nat × Nat) := [(128, 192), (224, 256), (1472, 1568)]

end

public section

theorem loop_clear : ∀ t < 3, ∀ p ∈ envF t, clear loopL p.1 p.2 = true := by decide

/-- **What a task reads stays** across a stretch that leaves its places and the blocks. -/
theorem FamsIn.keep {m0 m m' : MachineData} {t : Nat} {W : EqBufs} {eq : SplitEq} {b V1 V2 : Buf} {values : Array E} {id idp : List (Nat × Nat)} {c : E} {q : BitVec 64} {rows pairs : Nat} {hold : List (BitVec 64 × Nat)} {L : List (Nat × Nat)}
    (I : FamsIn m0 t W eq b values V1 id V2 idp c q rows pairs hold m) (ht : t < 3) (hf : FrSame m0 L m.dmem m'.dmem) (hL : ∀ p ∈ envF t, clear L p.1 p.2 = true) (ho : OwnSame hold m.dmem m'.dmem) : FamsIn m0 t W eq b values V1 id V2 idp c q rows pairs hold m' := by
  have hb : ∀ p ∈ envF t, p.1 + p.2 ≤ 3072 := fun p hp ↦ (envF_ok t ht p hp).1
  have ag : ∀ {o n : Nat}, (o, n) ∈ envF t → Ag m.dmem m'.dmem (gf m0 o) n := fun h ↦ hf.ag (hL _ h) (hb _ h)
  have fw1 : ∀ {o v : Nat}, (o, 8) ∈ envF t → FW m0 m o v → FW m0 m' o v := fun h hw ↦ Ag.word hw (ag h)
  have a : Ag m.dmem m'.dmem (gf m0 (tr t)) 24 := ag (by simp [envF])
  obtain ⟨cap, x0, x1, x2, x3⟩ := I.vec
  exact ⟨⟨cap, Ag.usize x0 (a.head (by omega)), Ag.usize x1 (a.part (by omega)), Ag.usize x2 (a.part (by omega)), x3⟩, ⟨Ag.es I.values.1 (by rw [Array.length_toList]; exact Buf.ag (b := b) (z := 24) ho I.values.2.2 I.values.2.1), I.values.2⟩,
    ⟨I.id.1.keep (ag (by simp [envF])), Ag.ranges I.id.2.1 (Buf.ag (b := V1) (z := 16) ho I.id.2.2 I.id.1.le), I.id.2.2⟩, ⟨I.idp.1.keep (ag (by simp [envF])), Ag.ranges I.idp.2.1 (Buf.ag (b := V2) (z := 16) ho I.idp.2.2 I.idp.1.le), I.idp.2.2⟩,
    Ag.es I.c (ag (by simp [envF])), ⟨I.weights.1.keep (ag (by simp [envF])) ho I.weights.2, I.weights.2⟩, fun j hj ↦ by
      have := (ag (o := 1216) (n := 64) (by simp [envF])).part (o := 8 * j) (k := 8) (by omega)
      rw [off, ← gf_add] at this
      exact Ag.word (I.env j hj) this, fw1 (by simp [envF]) I.pairs, fw1 (by simp [envF]) I.rows, fw1 (by simp [envF]) I.dst⟩

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 h0 : MachineData} {k : Nat} {s0 st : MachineState}
  {lines : Nat → BitVec 64 × Nat} {R : MachineState → Prop} {l1 l2 hold : List (BitVec 64 × Nat)} {pv : VecHdr} {sp : Sponge} {bytes : List UInt8} {L : List (Nat × Nat)} {t : Nat}

local notation "Path'" => Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 Reg64.rdx) g.ps
local notation "Home'" => Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0

set_option maxHeartbeats 2000000 in
/-- **The loop over the tasks**, with `d + 1` of them left. -/
theorem task_loop (H : Home') (hp : Placed productsCode k) (hop : ∀ b ∈ openBlocks g.ps.heap, b ∈ σ.live) (Rt : RoAt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) m0 readOnly) (hT : TablesAt m0 S productsRodata) (hfs : FamsSpec rt Sr) (hSr : Sr + 3184 ≤ S) (ht : t < 3)
    {W : EqBufs} {eq : SplitEq} {b V1 V2 : Buf} {s : Layer} {c : E} {q : BitVec 64} {rows pairs N : Nat} (hrep : Rep s.values s.ones s.logicalRows) (hso : Sorted s.ones) (h2 : s.logicalRows % 2 = 0) (hr : rows = (s.values.size / 4 + 1) / 2) (hpr : pairs = (rows + 1) / 2)
    (hN : N = (pairs + 15) / 16) (hNb : N < 2 ^ 63) (hlo : eq.loBits < 64) (hcov : EqCovers eq pairs) (hwr : 24 * s.values.size < 2 ^ 63) (hq : (q, 96 * rows) ∈ l1 ++ l2) (hn : (q, 96 * rows) ∉ hold) (hq8 : q.toNat % 8 = 0)
    (cont : ∀ st', st'.pc = Host.addrOf (k + 7028) → Path' wrF hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st'.data → FamsIn m0 t W eq b s.values V1 (coarsen s.ones 1) V2 (coarsen (coarsen s.ones 1) 1) c q rows pairs hold st'.data →
      reg st'.data .r14 = reg st.data .r14 → reg st'.data .r15 = reg st.data .r15 → FrSame m0 loopL st.data.dmem st'.data.dmem →
      Gath m0 st'.data (sumTasks N fun i ↦ (LayerState.foldAndMessageTask c eq s.values rows pairs (coarsen s.ones 1) (coarsen (coarsen s.ones 1) 1) i).2) → EsAt st'.data.dmem q (rowsTo s.values c rows) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    ∀ (d w : Nat) (st1 : MachineState), w + (d + 1) = N → st1.pc = Host.addrOf (k + 6686) → Path' wrF hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st1.data →
      FamsIn m0 t W eq b s.values V1 (coarsen s.ones 1) V2 (coarsen (coarsen s.ones 1) 1) c q rows pairs hold st1.data → reg st1.data .rbx = BitVec.ofNat 64 w → reg st1.data .r12 = BitVec.ofNat 64 N → reg st1.data .r14 = reg st.data .r14 → reg st1.data .r15 = reg st.data .r15 →
      FrSame m0 loopL st.data.dmem st1.data.dmem → Gath m0 st1.data (sumTasks w fun i ↦ (LayerState.foldAndMessageTask c eq s.values rows pairs (coarsen s.ones 1) (coarsen (coarsen s.ones 1) 1) i).2) → EsAt st1.data.dmem q (rowsTo s.values c (32 * w)) →
      Reaches s0 st1 → Eventually (step1 Host.exe) R st1 := by
  have eL : ∀ p ∈ envF t, clear loopL p.1 p.2 = true := loop_clear t ht
  have mono : ∀ {L' : List (Nat × Nat)} {m m' : MachineData}, within L' loopL = true → FrSame m0 L' m.dmem m'.dmem → FrSame m0 loopL m.dmem m'.dmem := fun h hf ↦ hf.mono h
  intro d
  induction d with
  | zero | succ d ih =>
    intro w st1 hwd pc1 P1 I1 hbx h12 h14 h15 f01 G1 E1 s1
    have hwp : 16 * w < pairs := by omega
    let vs : List (BitVec 64) := [0, 0, BitVec.ofNat 64 w]
    have hrs : atTask.regions (ghosts m0 vs) = frameReg m0 :: [] := rfl
    refine P1.walk H (psIn g m0) hp task_ok (bs := []) ⟨rfl, rfl, rfl, rfl, rfl⟩ hrs (fun _ h ↦ by cases h) .nil pc1 ⟨hbx, trivial⟩ (fs := []) (ms := []) trivial trivial trivial trivial (c := (0, 0)) (.inl rfl)
      (fun w' hw p hp' ↦ by rw [List.mem_singleton.mp hw] at hp'; cases hp') s1 ⟨fun st2 Gt s2 hlv ↦ ?_, trivial⟩
    obtain ⟨P2, q2⟩ := hlv rfl
    obtain ⟨-, f2, -, r2, -, -⟩ := Gt.live rfl
    have f2 : FrSame m0 [] st1.data.dmem st2.data.dmem := f2
    obtain ⟨g1, g2⟩ := Gt.stop _ rfl
    have o2 : OwnSame (l1 ++ pv.block 1 ++ l2) st1.data.dmem st2.data.dmem := fun x hx q hq ↦ q2 q (P1.kept.own_stk H hx hq) fun h ↦ (h rfl).elim
    have hcm : (q, 96 * rows) ∈ l1 ++ pv.block 1 ++ l2 := (List.mem_append.mp hq).elim (fun h ↦ List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _)
    have es_keep : ∀ {m m' : MachineData} {n : Nat}, OwnSame (l1 ++ pv.block 1 ++ l2) m.dmem m'.dmem → n ≤ rows → EsAt m.dmem q (rowsTo s.values c n) → EsAt m'.dmem q (rowsTo s.values c n) := fun {m m' n} ho hn he ↦
      Ag.es he fun i hi ↦ ho _ hcm _ (by rw [rowsTo_length] at hi; exact inRange_lt' (by omega))
    have I2 := I1.keep ht (mono rfl f2) eL (o2.sub fun x hx ↦ P1.mem hx)
    refine task_call H hop Rt hT hfs hSr ht P2 g1 I2 hrep hso h2 hr hpr hwp hlo hcov hwr hq hn hq8 (r2.1.trans (frame_ptr H hrs 1472)) (r2.2.1.trans (frame_ptr H hrs 1216)) (by rw [r2.2.2.1]; show (BitVec.ofNat 64 w).toNat = w; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
      (es_keep o2 (by omega) E1) s2 fun st3 pc3 P3 f3 r3 o3 E3 M s3 ↦ ?_
    have I3 := I2.keep ht (mono (by decide) f3) eL o3
    let F := fun i ↦ (LayerState.foldAndMessageTask c eq s.values rows pairs (coarsen s.ones 1) (coarsen (coarsen s.ones 1) 1) i).2
    have G3 : Gath m0 st3.data (sumTasks w F) := fun j hj ↦
      have h1 := (by decide : ∀ j < 12, clear [(1472, 1568)] (accOff.getD j 0) 8 = true ∧ accOff.getD j 0 + 8 ≤ 3072) j hj
      f3.word h1.1 h1.2 (f2.word rfl h1.2 (G1 j hj))
    let vs2 : List (BitVec 64) := [0, 0, BitVec.ofNat 64 w, BitVec.ofNat 64 N] ++ (List.range 12).map (msgW (F w)) ++ (List.range 12).map (msgW (sumTasks w F))
    have gh : ∀ j < 12, ghosts m0 vs2 (22 + j) = msgW (F w) j ∧ ghosts m0 vs2 (34 + j) = msgW (sumTasks w F) j := fun j hj ↦ by
      match j, hj with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ => exact ⟨rfl, rfl⟩
    have hrs2 : atSum.regions (ghosts m0 vs2) = frameReg m0 :: [] := rfl
    have hc : ∀ {x : Bool}, (SBool.not (.cmp .eq .W64 (.var 21) (.bin .add .W64 (.var 20) (.lit 1)))).eval (atSum.envAt k (ghosts m0 vs2) st3.data) = x → x = !decide (N = w + 1) := fun {x} h ↦ by
      have h : (!CmpOp.eq.apply .W64 (BitVec.ofNat 64 N) (BinOp.apply .add .W64 (BitVec.ofNat 64 w) (BitVec.ofNat 64 1))) = x := h
      rw [Lin.add_apply, ← BitVec.ofNat_add, cmp_eq (by omega) (by omega) rfl] at h
      exact h.symm
    refine P3.walk H (psIn g m0) hp sum_ok (bs := [(128, 32), (160, 32), (224, 32), (1472, 32)]) ⟨rfl, rfl, rfl, rfl, by decide⟩ hrs2 (fun _ h ↦ by cases h) .nil (pc3.trans g2)
      ⟨(r3 .rbx rfl).trans r2.2.2.2.1, (r3 .r12 rfl).trans (r2.2.2.2.2.1.trans h12), trivial⟩
      (fs := ((List.range 12).map fun j ↦ (1472 + 8 * j, Sym.var (22 + j))) ++ (List.range 12).map fun j ↦ (accOff.getD j 0, Sym.var (34 + j))) (ms := []) (allOf_intro fun x hx ↦ ?_) trivial trivial trivial (c := (0, 0)) (.inl rfl)
      (fun w' hw p hp' ↦ ?_) s3 ⟨fun st4 G4 s4 hlv4 ↦ ?_, fun st4 G4 s4 hlv4 ↦ ?_, trivial⟩
    · rcases List.mem_append.mp hx with hx | hx <;> obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx <;> have hj := List.mem_range.mp hj
      · show FW m0 st3.data _ (ghosts m0 vs2 (22 + j)).toNat
        rw [(gh j hj).1]
        exact msg_words M hj
      · show FW m0 st3.data _ (ghosts m0 vs2 (34 + j)).toNat
        rw [(gh j hj).2]
        exact G3 j hj
    · simp only [wSum, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> cases hp'
    all_goals
      have hc4 := hc G4.conds.1
      obtain ⟨P4, q4⟩ := hlv4 rfl
      obtain ⟨-, f4, -, r4, w4, -⟩ := G4.live rfl
      have f4 : FrSame m0 [(128, 192), (224, 256)] st3.data.dmem st4.data.dmem := f4
      have o4 : OwnSame (l1 ++ pv.block 1 ++ l2) st3.data.dmem st4.data.dmem := fun x hx q hq ↦ q4 q (P3.kept.own_stk H hx hq) fun h ↦ (h rfl).elim
      have I4 := I3.keep ht (mono (by decide) f4) eL (o4.sub fun x hx ↦ P3.mem hx)
      have f04 := ((f01.into f2 rfl).into f3 (by decide)).into f4 (by decide)
      have E4 := es_keep o4 (Nat.min_le_right _ _) E3
      have Ga : Gath m0 st4.data (sumTasks (w + 1) F) := fun j hj ↦ by
        rw [sumTasks_succ, msgW_add]
        have h := mem_of_allOf w4 (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
        have e : (Sym.bin .xor .W64 (.var (34 + j)) (.var (22 + j))).eval (atSum.envAt k (ghosts m0 vs2) st3.data) = msgW (sumTasks w F) j ^^^ msgW (F w) j := by
          show BinOp.apply .xor .W64 (ghosts m0 vs2 (34 + j)) (ghosts m0 vs2 (22 + j)) = _
          rw [(gh j hj).1, (gh j hj).2, Lin.xor_apply]
        rw [← e]
        exact h
    · first
      | (exfalso
         have : N = w + 1 := by omega
         rw [decide_eq_true this] at hc4
         cases hc4)
      | refine ih (w + 1) st4 (by omega) (G4.stop _ rfl) P4 I4 (r4.1.trans ?_) r4.2.1 ?_ ?_ f04 Ga (by rw [Nat.min_eq_left (by omega)] at E4; exact E4) s4
        · show BinOp.apply .add .W64 (BitVec.ofNat 64 w) (BitVec.ofNat 64 1) = _
          rw [Lin.add_apply, ← BitVec.ofNat_add]
        · exact r4.2.2.1.trans ((r3 .r14 rfl).trans (r2.2.2.2.2.2.1.trans h14))
        · exact r4.2.2.2.1.trans ((r3 .r15 rfl).trans (r2.2.2.2.2.2.2.1.trans h15))
    · have e : N = w + 1 := by simpa using hc4
      rw [← e] at Ga
      rw [Nat.min_eq_right (by omega)] at E4
      exact cont st4 (G4.stop _ rfl) P4 I4 (r4.1.trans ((r3 .r14 rfl).trans (r2.2.2.2.2.2.1.trans h14))) (r4.2.1.trans ((r3 .r15 rfl).trans (r2.2.2.2.2.2.2.1.trans h15))) f04 Ga E4 s4

end

#guard_axioms task_loop

end ProverAsm.Bus.X64.Products.Round.Scal
