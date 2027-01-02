import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.Drop
import ProverAsm.Heavy

/-!
# The loop over the six tables

`Loop.all`: from the loop's head (3801) in table `t` to 4221, after the last table; `Loop.table` is one turn. `Libs` has the library's and the verifier's functions that the stretch calls.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.Cut ProverX64V3Clmul.Shim.ProveJoin.BusTables ProverX64V3Clmul.Shim.ProveJoin.Rows
open ProverAsm.Bus.X64.BodyKit hiding FrSame After FrSame.trans FrSame.mono callee_step rt_step pure_step malloc_step free_step
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Bus.X64.LayoutTables (TableAt TableShape FlushesAt Buf)
open ProverAsm.Contract.Prove.EntryImage (TablesImageTo)
open ProverAsm.Model.Layout.Verifier (tablesRs)

set_option linter.unusedSectionVars false
set_option maxRecDepth 4000

/-- **The functions that the stretch calls**, with `Sr` bytes of stack, and room for them. -/
structure Libs [Host] (rt : Runtime) (S Sr : Nat) : Prop where
  malloc : MallocSpec rt Sr
  free : FreeSpec rt Sr
  copy : MemcpySpec rt Sr
  cmp : Spec (Kraken.label! "bcmp") (fun m ↦ BcmpPre Sr m ∧ CallRule m) fun m m' ↦ BcmpPost Sr m m' ∧ m'.df = false
  alloc : RustAllocSpec rt Sr
  hole : HoleOff rt
  grow : ProverAsm.Runtime.X64.ReserveVerifier.ReserveAllocSpec rt Sr 16
  tables : TablesImageTo AllocStop rt Sr
  flushes : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutFlushesFlushes.code k
  forms : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutFormForm2.code k
  room : Sr + 144 + 2888 + 112 ≤ S
  room96 : 96 ≤ Sr
  noTable : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutTableTable3.code k

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own own'' own0 Xs Ys : List (BitVec 64 × Nat)} {d0 : DataMem} {k tc t f f' : Nat} {s0 st st' : MachineState} {R : MachineState → Prop} {vP vQ vC : VecHdr} {tp : BitVec 64} {ss : List TableShape} {ws ws' : List (Nat × Nat)}

local notation "Lp" => Loop rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0
local notation "Now" => Nw rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0
local notation "AtD" => AtDrop (rt := rt) (S := S) (σ := σ) (T := T) (pool := pool) (wp := wp) (tb := tb) (cell := cell) (sc := sc) (blocks := blocks) (W := W) (m0 := m0) (lines' := lines') (own0 := own0) (d0 := d0) (s0 := s0) (t := t)
local notation "Dp" => Dr (rt := rt) (S := S) (σ := σ) (T := T) (pool := pool) (wp := wp) (tb := tb) (cell := cell) (sc := sc) (blocks := blocks) (W := W) (m0 := m0) (lines' := lines') (own0 := own0) (d0 := d0) (s0 := s0) (t := t)

variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
include H


/-- **The columns' buffer**: from 4093 to 4100. -/
theorem drop_cols (hpl : Placed peCode k) (F : Libs rt S Sr) {ht' : t < ss.length} {hx : t < tablesRs.length} {i : Nat} (D : Dp vP vQ vC tp tc ss ht' hx 2936 σ' own (ss[t].columns.block 24 ++ (ss[t].padding.block 24 ++ ss[t].flushes.blocks)) i (dropWs tp tc t ss[t]) st) (hi : ss[t].names.length ≤ i) (hpc : st.pc = Host.addrOf (k + 4093))
    (r14 : reg st.data .r14 = (Kraken.label! "free").toBitVec) (r13 : reg st.data .r13 = vP.ptr) (rbp : reg st.data .rbp = BitVec.ofNat 64 (aB (t + 1))) (r12 : reg st.data .r12 = tp)
    (cont : ∀ st' σ'' own'', Dp vP vQ vC tp tc ss ht' hx 2936 σ'' own'' (ss[t].padding.block 24 ++ ss[t].flushes.blocks) i (dropWs tp tc t ss[t]) st' → st'.pc = Host.addrOf (k + 4100) → reg st'.data .r14 = (Kraken.label! "free").toBitVec → reg st'.data .r13 = vP.ptr →
      reg st'.data .rbp = BitVec.ofNat 64 (aB (t + 1)) → reg st'.data .rbx = tp + BitVec.ofNat 64 (104 * (t + 1)) → reg st'.data .r12 = tp → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have N := D.now
  have hSr : Sr + 2888 + 112 ≤ S := by have := F.room; omega
  have mf : ∀ b ∈ ss[t].flushes.blocks, b ∈ ss[t].columns.block 24 ++ (ss[t].padding.block 24 ++ ss[t].flushes.blocks) := fun b hb ↦ by simp [hb]
  have mf' : ∀ b ∈ ss[t].flushes.blocks, b ∈ ss[t].padding.block 24 ++ ss[t].flushes.blocks := fun b hb ↦ by simp [hb]
  have w1 : WordAt st.data.dmem (fr m0 160) 8 ss[t].columns.cap := D.lp.ws (160, rowV t ss[t] 0) (by simp)
  have w2 : WordAt st.data.dmem (fr m0 192) 8 ss[t].columns.ptr.toNat := D.lp.ws (192, rowV t ss[t] 1) (by simp)
  have w3 : WordAt st.data.dmem (fr m0 112) 8 (tp + BitVec.ofNat 64 (104 * (t + 1))).toNat := D.lp.ws (112, (tp + BitVec.ofNat 64 (104 * (t + 1))).toNat) (by simp)
  have hcap : ∀ {E : Env} {b : Bool} {g : Nat}, (no (.var g)).eval E = b → (Sym.var g).eval E = BitVec.ofNat 64 ss[t].columns.cap → (b = true ↔ ss[t].columns.cap = 0) := fun {E b g} h e ↦ by
    rw [isE_iff h, e, show (BusInputs.L 0).eval E = BitVec.ofNat 64 0 from rfl]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    have := congrArg BitVec.toNat h
    rwa [ofNat_lt (word_lt w1), ofNat_lt (by omega)] at this
  refine go H hpl N.kept okCols [0, 0, vP.ptr, BitVec.ofNat 64 (aB (t + 1)), tp, BitVec.ofNat 64 ss[t].columns.cap, ss[t].columns.ptr, tp + BitVec.ofNat 64 (104 * (t + 1))] 0 rfl rfl hpc (fun _ hr ↦ absurd hr List.not_mem_nil) List.Pairwise.nil (.inl rfl) N.reach ⟨r14, r13, rbp, r12, trivial⟩ ⟨word_ofNat w1, w2, w3, trivial⟩ rfl trivial trivial trivial ⟨trivial, rfl, trivial⟩ rfl
    ⟨fun st1 G hk ↦ ?_, fun st1 G hk ↦ ?_, trivial⟩
  · have hz := (hcap G.conds.1 rfl).mp rfl
    have D1 := D.walk H (f := 2936) (i' := i) (ws' := dropWs tp tc t ss[t]) [] G hk rfl rfl (G.frame.mono rfl) (fun _ h ↦ h) rfl rfl (Nat.le_refl i) (fun h ↦ absurd h (by omega)) mf
    rw [show ss[t].columns.block 24 ++ (ss[t].padding.block 24 ++ ss[t].flushes.blocks) = ss[t].padding.block 24 ++ ss[t].flushes.blocks by rw [show ss[t].columns.block 24 = [] by unfold Buf.block; rw [ite_eq_left hz]]; rfl] at D1
    obtain ⟨g1, g2, g3, g4, g5, -⟩ := G.regs
    exact cont st1 σ' own D1 G.pc g1 g2 g3 g4 g5
  · have hz : ss[t].columns.cap ≠ 0 := fun h ↦ Bool.false_ne_true ((hcap G.conds.1 rfl).mpr h)
    have D1 := D.walk H (f := 2944) (i' := i) (ws' := dropWs tp tc t ss[t]) [] G hk rfl rfl (G.frame.mono rfl) (fun _ h ↦ h) rfl rfl (Nat.le_refl i) (fun h ↦ absurd h (by omega)) mf
    obtain ⟨g0, g1, g2, g3, g4, g5, -⟩ := G.regs
    refine D1.free H (b := (ss[t].columns.ptr, 24 * ss[t].columns.cap)) (Bs' := ss[t].padding.block 24 ++ ss[t].flushes.blocks) (i' := i) F.free hSr G.pc.1 ?_ g0 rfl (Nat.le_refl i) (fun h ↦ absurd h (by omega)) mf' fun st2 σ2 own2 D2 A2 ↦
      cont st2 σ2 own2 D2 (A2.pc.trans G.pc.2) ((A2.regs .r14 rfl).trans g1) ((A2.regs .r13 rfl).trans g2) ((A2.regs .rbp rfl).trans g3) ((A2.regs .rbx rfl).trans g4) ((A2.regs .r12 rfl).trans g5)
    unfold Buf.block
    rw [ite_eq_right hz]
    exact .refl _

/-- **The padding's buffer**: from 4100 to 4106. -/
theorem drop_pads (hpl : Placed peCode k) (F : Libs rt S Sr) {ht' : t < ss.length} {hx : t < tablesRs.length} {i : Nat} (D : Dp vP vQ vC tp tc ss ht' hx 2936 σ' own (ss[t].padding.block 24 ++ ss[t].flushes.blocks) i (dropWs tp tc t ss[t]) st) (hi : ss[t].names.length ≤ i) (hpc : st.pc = Host.addrOf (k + 4100))
    (r14 : reg st.data .r14 = (Kraken.label! "free").toBitVec) (r13 : reg st.data .r13 = vP.ptr) (rbp : reg st.data .rbp = BitVec.ofNat 64 (aB (t + 1))) (r12 : reg st.data .r12 = tp)
    (rbx : reg st.data .rbx = tp + BitVec.ofNat 64 (104 * (t + 1)))
    (cont : ∀ st' σ'' own'', Dp vP vQ vC tp tc ss ht' hx 2936 σ'' own'' (ss[t].flushes.blocks) i (dropWs tp tc t ss[t]) st' → st'.pc = Host.addrOf (k + 4106) → reg st'.data .r14 = (Kraken.label! "free").toBitVec → reg st'.data .r13 = vP.ptr →
      reg st'.data .rbp = BitVec.ofNat 64 (aB (t + 1)) → reg st'.data .rbx = tp + BitVec.ofNat 64 (104 * (t + 1)) → reg st'.data .r12 = tp → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have N := D.now
  have hSr : Sr + 2888 + 112 ≤ S := by have := F.room; omega
  have mf : ∀ b ∈ ss[t].flushes.blocks, b ∈ ss[t].padding.block 24 ++ ss[t].flushes.blocks := fun b hb ↦ by simp [hb]
  have mf' : ∀ b ∈ ss[t].flushes.blocks, b ∈ ss[t].flushes.blocks := fun b hb ↦ by simp [hb]
  have w1 : WordAt st.data.dmem (fr m0 504) 8 ss[t].padding.cap := D.lp.ws (504, rowV t ss[t] 3) (by simp)
  have w2 : WordAt st.data.dmem (fr m0 512) 8 ss[t].padding.ptr.toNat := D.lp.ws (512, rowV t ss[t] 4) (by simp)
  have hcap : ∀ {E : Env} {b : Bool} {g : Nat}, (no (.var g)).eval E = b → (Sym.var g).eval E = BitVec.ofNat 64 ss[t].padding.cap → (b = true ↔ ss[t].padding.cap = 0) := fun {E b g} h e ↦ by
    rw [isE_iff h, e, show (BusInputs.L 0).eval E = BitVec.ofNat 64 0 from rfl]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    have := congrArg BitVec.toNat h
    rwa [ofNat_lt (word_lt w1), ofNat_lt (by omega)] at this
  refine go H hpl N.kept okPads [0, 0, vP.ptr, BitVec.ofNat 64 (aB (t + 1)), tp, 0, 0, tp + BitVec.ofNat 64 (104 * (t + 1)), BitVec.ofNat 64 ss[t].padding.cap, ss[t].padding.ptr] 0 rfl rfl hpc (fun _ hr ↦ absurd hr List.not_mem_nil) List.Pairwise.nil (.inl rfl) N.reach ⟨r14, r13, rbp, r12, rbx, trivial⟩ ⟨word_ofNat w1, w2, trivial⟩ rfl trivial trivial trivial ⟨trivial, rfl, trivial⟩ rfl
    ⟨fun st1 G hk ↦ ?_, fun st1 G hk ↦ ?_, trivial⟩
  · have hz := (hcap G.conds.1 rfl).mp rfl
    have D1 := D.walk H (f := 2936) (i' := i) (ws' := dropWs tp tc t ss[t]) [] G hk rfl rfl (G.frame.mono rfl) (fun _ h ↦ h) rfl rfl (Nat.le_refl i) (fun h ↦ absurd h (by omega)) mf
    rw [show ss[t].padding.block 24 ++ ss[t].flushes.blocks = ss[t].flushes.blocks by rw [show ss[t].padding.block 24 = [] by unfold Buf.block; rw [ite_eq_left hz]]; rfl] at D1
    obtain ⟨g1, g2, g3, g4, g5, -⟩ := G.regs
    exact cont st1 σ' own D1 G.pc g1 g2 g3 g4 g5
  · have hz : ss[t].padding.cap ≠ 0 := fun h ↦ Bool.false_ne_true ((hcap G.conds.1 rfl).mpr h)
    have D1 := D.walk H (f := 2944) (i' := i) (ws' := dropWs tp tc t ss[t]) [] G hk rfl rfl (G.frame.mono rfl) (fun _ h ↦ h) rfl rfl (Nat.le_refl i) (fun h ↦ absurd h (by omega)) mf
    obtain ⟨g0, g1, g2, g3, g4, g5, -⟩ := G.regs
    refine D1.free H (b := (ss[t].padding.ptr, 24 * ss[t].padding.cap)) (Bs' := ss[t].flushes.blocks) (i' := i) F.free hSr G.pc.1 ?_ g0 rfl (Nat.le_refl i) (fun h ↦ absurd h (by omega)) mf' fun st2 σ2 own2 D2 A2 ↦
      cont st2 σ2 own2 D2 (A2.pc.trans G.pc.2) ((A2.regs .r14 rfl).trans g1) ((A2.regs .r13 rfl).trans g2) ((A2.regs .rbp rfl).trans g3) ((A2.regs .rbx rfl).trans g4) ((A2.regs .r12 rfl).trans g5)
    unfold Buf.block
    rw [ite_eq_right hz]
    exact .refl _

/-- **The table's `Flushes`, and the step to the next table**: from 4106. -/
theorem drop_flushes (hpl : Placed peCode k) (F : Libs rt S Sr) (ht : t < 6) {ht' : t < ss.length} {hx : t < tablesRs.length} {i : Nat} (D : Dp vP vQ vC tp tc ss ht' hx 2936 σ' own (ss[t].flushes.blocks) i (dropWs tp tc t ss[t]) st) (hi : ss[t].names.length ≤ i) (hpc : st.pc = Host.addrOf (k + 4106))
    (r13 : reg st.data .r13 = vP.ptr) (rbp : reg st.data .rbp = BitVec.ofNat 64 (aB (t + 1))) (r12 : reg st.data .r12 = tp) (rbx : reg st.data .rbx = tp + BitVec.ofNat 64 (104 * (t + 1)))
    (cont : ∀ st' σ'' own'', Lp 2936 σ'' own'' vP vQ vC (aB (t + 1)) (aB (t + 1)) (aC (t + 1)) tp tc ss (t + 1) (headWs tp tc (t + 1)) st' → st'.pc = Host.addrOf (k + if t = 5 then 4221 else 3801) → reg st'.data .rax = tp + BitVec.ofNat 64 (104 * (t + 1)) →
      reg st'.data .r13 = vP.ptr → reg st'.data .rbp = BitVec.ofNat 64 (aB (t + 1)) → reg st'.data .r14 = BitVec.ofNat 64 (aB (t + 1)) → reg st'.data .r12 = tp → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have N := D.now
  obtain ⟨kf, p1⟩ := F.flushes
  obtain ⟨k2, p2⟩ := F.forms
  refine go H hpl N.kept okFlush [0, 0, vP.ptr, BitVec.ofNat 64 (aB (t + 1)), tp, 0, 0, tp + BitVec.ofNat 64 (104 * (t + 1))] 0 rfl rfl hpc (fun _ hr ↦ absurd hr List.not_mem_nil) List.Pairwise.nil (.inl rfl) N.reach ⟨r13, rbp, r12, rbx, trivial⟩ trivial rfl trivial trivial trivial ⟨rfl, trivial⟩ rfl
    ⟨fun st1 G hk ↦ ?_, trivial⟩
  have D1 := D.walk H (f := 2944) (i' := i) (ws' := dropWs tp tc t ss[t]) [] G hk rfl rfl (G.frame.mono rfl) (fun _ h ↦ h) rfl rfl (Nat.le_refl i) (fun h ↦ absurd h (by omega)) fun _ h ↦ h
  obtain ⟨g1, g2, g3, g4, g5, -⟩ := G.regs
  refine D1.now.flushes H p1 p2 F.free F.room (.refl _) G.pc.1 (g3.trans (fp_eval H rfl 528)) D1.fl (rows_full t hx) fun st2 σ2 own2 kp N2 A2 O2 ↦ ?_
  have h2 := D1.lp.keep (ws' := headWs tp tc (t + 1) ++ [(144, aB (t + 1))]) N2 A2.frame O2 (fun _ hp ↦ by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; tauto) rfl
  have hb : (tp, 104 * tc) ∈ own2 := N2.mem _ (by simp [loopXs])
  obtain ⟨sn, -⟩ := part_seen H N2.kept (n := 624) hb (by have := h2.six.2; omega) (by omega)
  refine go H hpl N2.kept (okNext t ht) [0, 0, vP.ptr, 0, tp, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, tp] 0 rfl rfl (A2.pc.trans G.pc.2) (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact sn) (List.pairwise_singleton _ _) (.inl rfl) N2.reach
    ⟨(A2.regs .r13 rfl).trans g5, (A2.regs .rbp rfl).trans g2, (A2.regs .r12 rfl).trans g4, (A2.regs .rbx rfl).trans (g1.trans (by exact (ptr_eval (p := tp) _ 1 (104 * (t + 1)) rfl).symm)), trivial⟩
    ⟨(congrArg (fun v : BitVec 64 ↦ WordAt st2.data.dmem (fr m0 104) 8 v.toNat) (ptr_eval (p := tp) _ 1 624 rfl)).mpr (h2.ws (104, (tp + 624#64).toNat) (by simp)), word_ofNat (h2.ws (144, aB (t + 1)) (by simp)), trivial⟩ rfl trivial trivial trivial ⟨trivial, trivial⟩ rfl
    ⟨fun st3 G3 hk3 ↦ ?_, trivial⟩
  obtain ⟨N3, o3⟩ := N2.walk H G3 hk3 rfl rfl
  have h3 := h2.keep (ws' := headWs tp tc (t + 1)) (L := []) N3 (G3.frame.mono rfl) o3 (fun _ hp ↦ List.mem_append_left _ hp) rfl
  obtain ⟨b1, b2, b3, b4, b5, -⟩ := G3.regs
  exact cont st3 σ2 own2 h3 G3.pc (b1.trans (by exact ptr_eval (p := tp) _ 1 (104 * (t + 1)) rfl)) b4 b2 b5 b3

/-- **The code at the head of the loop** in table `t`, or after the last table. -/
structure AtHead (k : Nat) (vP vQ vC : VecHdr) (tp : BitVec 64) (tc : Nat) (ss : List TableShape) (σ' : RtState) (own : List (BitVec 64 × Nat)) (t : Nat) (st : MachineState) : Prop where
  lp : Lp 2936 σ' own vP vQ vC (aB t) (aB t) (aC t) tp tc ss t (headWs tp tc t) st
  pc : st.pc = Host.addrOf (k + if t = 6 then 4221 else 3801)
  rax : reg st.data .rax = tp + BitVec.ofNat 64 (104 * t)
  r13 : reg st.data .r13 = vP.ptr
  rbp : reg st.data .rbp = BitVec.ofNat 64 (aB t)
  r14 : reg st.data .r14 = BitVec.ofNat 64 (aB t)
  r12 : reg st.data .r12 = tp

end


section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own own'' own0 Xs Ys : List (BitVec 64 × Nat)} {d0 : DataMem} {k tc t f f' : Nat} {s0 st st' : MachineState} {R : MachineState → Prop} {vP vQ vC : VecHdr} {tp : BitVec 64} {ss : List TableShape} {ws ws' : List (Nat × Nat)}

local notation "Lp" => Loop rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0
local notation "Now" => Nw rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0
local notation "AtD" => AtDrop (rt := rt) (S := S) (σ := σ) (T := T) (pool := pool) (wp := wp) (tb := tb) (cell := cell) (sc := sc) (blocks := blocks) (W := W) (m0 := m0) (lines' := lines') (own0 := own0) (d0 := d0) (s0 := s0) (t := t)
local notation "Dp" => Dr (rt := rt) (S := S) (σ := σ) (T := T) (pool := pool) (wp := wp) (tb := tb) (cell := cell) (sc := sc) (blocks := blocks) (W := W) (m0 := m0) (lines' := lines') (own0 := own0) (d0 := d0) (s0 := s0) (t := t)
local notation "AtH" => AtHead (rt := rt) (S := S) (σ := σ) (T := T) (pool := pool) (wp := wp) (tb := tb) (cell := cell) (sc := sc) (blocks := blocks) (W := W) (m0 := m0) (lines' := lines') (own0 := own0) (d0 := d0) (s0 := s0)

variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
include H

/-- **A turn of the loop.** -/
theorem Loop.table (hpl : Placed peCode k) (F : Libs rt S Sr) (E : Ends s0 k R) (Ro : RoAt S σ T pool wp tb cell sc blocks rw m0 [(addrOf cntL, 3)]) (hc : BytesAt m0.dmem (addrOf cntL) [99, 110, 116]) (ht : t < 6) {vP vQ vC : VecHdr} (A : AtH k vP vQ vC tp tc ss σ' own t st)
    (cont : ∀ st' σ'' own'' vP' vQ' vC', AtH k vP' vQ' vC' tp tc ss σ'' own'' (t + 1) st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hSr : Sr + 2888 + 112 ≤ S := by have := F.room; omega
  have ht' : t < ss.length := by rw [A.lp.six.1]; exact ht
  have hx : t < tablesRs.length := by rw [tables_six]; exact ht
  have pc := A.pc
  rw [ite_eq_right (by omega)] at pc
  refine A.lp.push H hpl F.grow hSr E ht ht' pc A.rax A.r13 A.rbp A.r14 A.r12 fun st1 σ1 own1 vP1 h1 p1 a1 a2 a3 a4 ↦ ?_
  refine h1.pull H hpl F.grow hSr E ht ht' p1 a1 a2 a3 a4 rfl fun st2 σ2 own2 vQ2 h2 p2 b1 b2 b3 b4 ↦ ?_
  refine h2.count H hpl F.grow F.cmp hSr Ro hc E ht ht' p2 b1 b2 b3 b4 rfl (by simp [rowV]) fun st3 σ3 own3 vC3 h3 ⟨p3, c1, c2, c3, c4, c5⟩ ↦ ?_
  refine h3.dropStart H hpl ht ht' hx p3 c1 c2 c3 c4 c5 fun st4 A4 p4 ↦ ?_
  refine drop_from H hpl F.free hSr ht (fun st5 σ5 own5 A5 p5 ↦ ?_) (nS t - 1) 0 st4 σ3 own3 (by have := (cnt_all t ht).2.1; omega) A4 p4
  have hn : ss[t].names.length ≤ nS t := Nat.le_of_eq A5.cap.1
  have D5 := A5.dr
  rw [show namesB ss[t] (nS t) = [] by unfold namesB; rw [List.drop_eq_nil_of_le hn]; rfl, List.nil_append] at D5
  refine drop_cols H hpl F D5 hn p5 A5.r14 A5.r13 A5.rbp A5.r12 fun st6 σ6 own6 D6 p6 d1 d2 d3 d4 d5 ↦ ?_
  refine drop_pads H hpl F D6 hn p6 d1 d2 d3 d5 d4 fun st7 σ7 own7 D7 p7 e1 e2 e3 e4 e5 ↦ ?_
  refine drop_flushes H hpl F ht D7 hn p7 e2 e3 e5 e4 fun st8 σ8 own8 h8 p8 f1 f2 f3 f4 f5 ↦ cont st8 σ8 own8 vP1 vQ2 vC3 ⟨h8, ?_, f1, f2, f3, f4, f5⟩
  rw [p8]
  by_cases h5 : t = 5
  · rw [ite_eq_left h5, ite_eq_left (by omega)]
  · rw [ite_eq_right h5, ite_eq_right (by omega)]

/-- **The loop from table `t` on.** -/
theorem Loop.all (hpl : Placed peCode k) (F : Libs rt S Sr) (E : Ends s0 k R) (Ro : RoAt S σ T pool wp tb cell sc blocks rw m0 [(addrOf cntL, 3)]) (hc : BytesAt m0.dmem (addrOf cntL) [99, 110, 116])
    (cont : ∀ st' σ'' own'' vP' vQ' vC', AtH k vP' vQ' vC' tp tc ss σ'' own'' 6 st' → Eventually (step1 Host.exe) R st') :
    ∀ n t st σ' own vP vQ vC, n + t = 6 → AtH k vP vQ vC tp tc ss σ' own t st → Eventually (step1 Host.exe) R st
  | 0, t, st, σ', own, vP, vQ, vC, ht, A => cont st σ' own vP vQ vC ((by omega : t = 6) ▸ A)
  | n + 1, t, st, σ', own, vP, vQ, vC, ht, A => Loop.table H hpl F E Ro hc (by omega) A fun st' σ'' own'' vP' vQ' vC' A' ↦ Loop.all hpl F E Ro hc cont n (t + 1) st' σ'' own'' vP' vQ' vC' (by omega) A'

end

#guard_axioms Loop.all

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
