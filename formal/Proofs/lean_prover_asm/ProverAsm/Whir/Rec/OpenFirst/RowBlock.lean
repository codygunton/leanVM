module

public import ProverAsm.Whir.Rec.OpenFirst.RowFind
public import ProverAsm.Whir.Rec.Kit.Cuts
public import ProverAsm.Whir.Rec.Kit.Step
public import ProverAsm.Whir.Rec.Kit.Heap
import all ProverAsm.Whir.Rec.OpenFirst.RowWalks
import ProverAsm.Whir.Rec.OpenFirst.Fill
import ProverAsm.Whir.Rec.OpenFirst.FillRow
import ProverX64V3Clmul.Whir.Open.HeapWalk.Block
import ProverAsm.Whir.Rec.OpenLater.Back
import ProverAsm.Heavy

/-!
# The openings of level 0: one opened leaf's row (x86-64)

- `row_block`: from directive 3838 the row's block is allocated and the lanes are copied to it, up to directive 3807. Or the block was refused.
- `row_put`: the block goes to the list of the rows, and the loop goes on or ends.
- `row_turn`: a turn of the loop, from 3817 to 3817 or to 3977.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes)
open ProverAsm.Whir.Rec.Kit ProverX64V3Clmul.Whir.Open ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverX64V3Clmul.KeccakGkr.RowsSums

set_option linter.unusedSectionVars false

public section

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 mA : MachineData} {lines : Nat → BitVec 64 × Nat} {own R : List (BitVec 64 × Nat)} {k : Nat} {s0 st : MachineState} {sp gp rp tp : BitVec 64} {cS cX cG : Nat} {Q X G idx : Nat → Nat}
  {l n w N tag i : Nat} {Z : MachineState → Prop}
variable (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hS : recFrame + 8 ≤ S) (hp : Placed recCode k)
  (C : RowCx ps m0 own R sp gp rp tp cS cX cG Q X G idx l n w N tag mA)
include H hAr hS hp C

local notation "Head'" => HeadAt rt S σ T pool wp tb cell sc blocks ps m0 σ' lines own R sp gp tp l N i mA
local notation "Go" => Eventually (step1 Host.exe)

omit C in
/-- The refused block of 9243. -/
theorem refused_row {lines1 : Nat → BitVec 64 × Nat} {own1 : List (BitVec 64 × Nat)} (hk : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines1 own1 st.data) (hpc : st.pc = Host.addrOf (k + 9243)) (hr : Reaches s0 st)
    (cont : ∀ st', RefusedExit st' → Reaches s0 st' → Go Z st') : Go Z st := by
  have hM := Mid.start (L := []) (R := []) hk
  have hA : Mid8At m0 [] u43 (mg m0 st.data [] [] []) := rfl
  refine mid_walk8 H hAr hM hS hp y43 hA extra_nil .nil hpc (us := [680]) (os := []) rfl rfl (by decide) rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl trivial trivial trivial trivial ⟨rfl, trivial⟩ hr ⟨fun st' hl hr' ↦ ?_, trivial⟩
  refine cont st' (.inl ⟨hl.2.2.1, ?_⟩) hr'
  rw [leaf_reg hl (v := .lit 1) rfl]
  exact (show BitVec.ofNat 64 1 ≠ 0 by decide)

omit H hAr hS hp C in
theorem site_row : (3856, some rustAllocLabel) ∈ callsIn recCode 0 recCode.length := by decide +kernel

omit H hAr hS hp C in
theorem row_ring (p x y : BitVec 64) : p + (96#64 - y) + (x + y) = p + (x + BitVec.ofNat 64 96) := by bv_omega

omit H hAr hS hp C in
/-- The address where the loop of sixteen words reads. -/
theorem row_src {E : Env} {a x y : NativeRustcX64.Sym} {p : BitVec 64} {j w' u z : Nat} (ha : a.eval E = p + (96#64 - BitVec.ofNat 64 u)) (hx : x.eval E = BitVec.ofNat 64 j) (hy : y.eval E = BitVec.ofNat 64 w') (hz : (j * 8 + 8) * w' = z + u) :
    (NativeRustcX64.Sym.bin .add .W64 a (.bin .mul .W64 (.bin .add .W64 (.bin .mul .W64 x (.lit 8)) (.lit 8)) y)).eval E = p + BitVec.ofNat 64 (z + 96) := by
  have e1 : (NativeRustcX64.Sym.bin .mul .W64 (.bin .add .W64 (.bin .mul .W64 x (.lit 8)) (.lit 8)) y).eval E = BitVec.ofNat 64 z + BitVec.ofNat 64 u := by
    rw [← BitVec.ofNat_add, ← hz]
    exact nv_mulv (nv_add (b := .lit 8) (y := 8) (nv_mul hx 8) rfl) hy
  show a.eval E + NativeRustcX64.Sym.eval E (.bin .mul .W64 (.bin .add .W64 (.bin .mul .W64 x (.lit 8)) (.lit 8)) y) = _
  rw [ha, e1, BitVec.ofNat_add]
  exact row_ring _ _ _

/-- The word of a row where its lanes start. -/
@[expose] def _root_.ProverAsm.Whir.Rec.OpenFirst.laneStart (w n : Nat) (idx : Nat → Nat) (t : Nat) : Nat := w * idx t + (w - n)

omit H hAr hS hp in
theorem RowCx.lane (hN : i < N) : laneStart w n idx i + n = w * (idx i + 1) ∧ laneStart w n idx i + n ≤ w * l ∧ w * l ≤ 2 ^ 34 := by
  obtain ⟨z1, z2, z3, z4, z5, z6, z7⟩ := C.sizes
  have h1 := Nat.mul_le_mul_left w (C.mem i hN).1
  have h2 := Nat.mul_le_mul z3 z7
  have e : w * (idx i + 1) = w * idx i + w := Nat.mul_succ _ _
  have h1 : w * (idx i + 1) ≤ w * l := h1
  unfold laneStart
  omega

omit H hAr hS hp in
/-- What the copy reads, in a state after the allocation. -/
theorem RowCx.copy {own' : List (BitVec 64 × Nat)} {b : BitVec 64} (hN : i < N) (hb : (b, 8 * n) ∈ own' ∧ (b, 8 * n) ∉ (ps, proverStateBytes) :: own) (hs : ∀ x ∈ own, x ∈ own') :
    CopyCx ps m0 mA own' own rp b cG G (laneStart w n idx i) n w (idx i) := by
  obtain ⟨z1, z2, z3, z4, z5, z6, z7⟩ := C.sizes
  obtain ⟨l1, l2, l3⟩ := C.lane hN
  have hbG := C.bG
  have f : ∀ p ∈ rowW gp rp l n w N tag, fv m0 mA p.1 = p.2 := fun p hp ↦ (C.words p hp).2
  have g : ∀ {o : Nat} {x : BitVec 64}, fv m0 mA o = x.toNat → BitVec.ofNat 64 (fv m0 mA o) = x := fun h ↦ by rw [h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact ⟨⟨C.hR _ hbG.1, by omega⟩, hb, hs, fun t ht ↦ C.hG t (by omega), ⟨z1, by omega, by omega⟩, l1, f (16, w) (List.mem_of_getElem? (i := 0) rfl), f (368, n) (List.mem_of_getElem? (i := 8) rfl), g (f (528, _) (List.mem_of_getElem? (i := 9) rfl)), f (672, _) (List.mem_of_getElem? (i := 11) rfl),
    f (2024, _) (List.mem_of_getElem? (i := 13) rfl), f (2032, _) (List.mem_of_getElem? (i := 14) rfl), f (2600, _) (List.mem_of_getElem? (i := 16) rfl), g (f (2608, _) (List.mem_of_getElem? (i := 17) rfl))⟩

/-- **The copy, from the allocation's return on.** -/
theorem row_copy {v : Fin 5 → BitVec 64} (hv : v 0 = BitVec.ofNat 64 N ∧ v 1 = tp ∧ v 2 = BitVec.ofNat 64 i ∧ v 3 = sp ∧ v 4 = BitVec.ofNat 64 l) {own' : List (BitVec 64 × Nat)} {b : BitVec 64} {σ2 : RtState} {lines2 : Nat → BitVec 64 × Nat} (hN : i < N) (hk : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ2 lines2 own' st.data)
    (C2 : RowCx ps m0 own R sp gp rp tp cS cX cG Q X G idx l n w N tag st.data) (hb : (b, 8 * n) ∈ own' ∧ (b, 8 * n) ∉ (ps, proverStateBytes) :: own) (hs : ∀ x ∈ own, x ∈ own') (h0 : b ≠ 0)
    (hpc : st.pc = Host.addrOf (k + 3857)) (hax : reg st.data .rax = b) (h13 : reg st.data .r13 = BitVec.ofNat 64 i) (hbp : reg st.data .rbp = sp) (hbx : reg st.data .rbx = tp) (h12 : reg st.data .r12 = BitVec.ofNat 64 (idx i))
    (h15 : reg st.data .r15 = BitVec.ofNat 64 (idx i * w)) (hr : Reaches s0 st)
    (cont : CopyEnd (fun j m ↦ CopyAt rt S σ T pool wp tb cell sc blocks ps m0 σ2 lines2 own' own st.data b G (laneStart w n idx i) n (idx i) v j m) k n
      (fv m0 st.data 128) s0 (Go Z)) : Go Z st := by
  obtain ⟨z1, z2, z3, z4, z5, z6, z7⟩ := C.sizes
  obtain ⟨l1, l2, l3⟩ := C.lane hN
  have i1 := (C.mem i hN).1
  have D := C2.copy hN hb hs
  have hM := Mid.start (L := []) (R := (ps, proverStateBytes) :: own) hk
  let rs : List (BitVec 64) := [b, 0, 0, tp, BitVec.ofNat 64 i, sp, 0, BitVec.ofNat 64 (idx i), BitVec.ofNat 64 (idx i * w)]
  have hA : Mid8At m0 [] u57 (mg m0 st.data [] rs []) := rfl
  let E := u57.envAt k (mg m0 st.data [] rs []) st.data
  have f : ∀ p ∈ rowW gp rp l n w N tag, (NativeRustcX64.Sym.var (1000 + p.1)).eval E = BitVec.ofNat 64 p.2 := fun p hp ↦ gfv.trans (by rw [show fv m0 st.data p.1 = p.2 from (C2.words p hp).2])
  have fa : ∀ {o : Nat} {x : BitVec 64}, (o, x.toNat) ∈ rowW gp rp l n w N tag → (NativeRustcX64.Sym.var (1000 + o)).eval E = x := fun {o x} h ↦ (f _ h).trans (by show BitVec.ofNat 64 x.toNat = x; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have f368 := f (368, n) (List.mem_of_getElem? (i := 8) rfl)
  have f40 := f (40, N) (List.mem_of_getElem? (i := 1) rfl)
  have f216 := f (216, l) (List.mem_of_getElem? (i := 6) rfl)
  have q16 := nv_not (nv_lt f368 (b := .lit 16) (y := 16) rfl (by omega) (by decide))
  have q4 := nv_not (nv_lt f368 (b := .lit 4) (y := 4) rfl (by omega) (by decide))
  have f176 : (NativeRustcX64.Sym.var (1000 + 176)).eval E = rp + BitVec.ofNat 64 (8 * (w - n)) := fa (o := 176) (x := rp + BitVec.ofNat 64 (8 * (w - n))) (List.mem_of_getElem? (i := 5) rfl)
  have f360 : (NativeRustcX64.Sym.var (1000 + 360)).eval E = rp + (96#64 - BitVec.ofNat 64 (8 * n)) := fa (o := 360) (x := rp + (96#64 - BitVec.ofNat 64 (8 * n))) (List.mem_of_getElem? (i := 7) rfl)
  have cx : (NativeRustcX64.Sym.bin .add .W64 (.var (1000 + 176)) (.bin .mul .W64 (.var 26) (.lit 8))).eval E = rp + BitVec.ofNat 64 (8 * laneStart w n idx i) := by
    refine pv_add f176 (nv_mul (a := .var 26) (x := idx i * w) (E := E) rfl 8) ?_
    unfold laneStart
    rw [Nat.mul_comm w (idx i)]
    omega
  have dx : (NativeRustcX64.Sym.bin .add .W64 (.var (1000 + 360)) (.bin .mul .W64 (.bin .add .W64 (.bin .mul .W64 (.var 25) (.lit 8)) (.lit 8)) (.var (1000 + 16)))).eval E = rp + BitVec.ofNat 64 (8 * laneStart w n idx i + 96) := by
    exact row_src f360 (x := .var 25) (j := idx i) rfl (f (16, w) (List.mem_of_getElem? (i := 0) rfl)) (by show (idx i * 8 + 8) * w = _; rw [← Nat.mul_add, l1]; ring)
  have next : ∀ {lf : Leaf} {st' : MachineState}, lf.Holds E k st' → lf.S.reg .rsp = some (.ptr 0 (8 : Nat)) → writesWithin lf.S [] = true → lf.S.reg .r14 = some (.reg .r14) →
      (lf.S.reg .rax = some (.var 18) ∧ lf.S.reg .r10 = some (.var (1000 + 40)) ∧ lf.S.reg .r11 = some (.var 21) ∧ lf.S.reg .r13 = some (.var 22) ∧ lf.S.reg .rbp = some (.var 23) ∧ lf.S.reg .rbx = some (.var (1000 + 216)) ∧
        lf.S.reg .r12 = some (.var 25)) → CopyAt rt S σ T pool wp tb cell sc blocks ps m0 σ2 lines2 own' own st.data b G (laneStart w n idx i) n (idx i) v 0 st'.data :=
    fun {lf st'} hl hsp hw h14 hg ↦ by
    obtain ⟨hm, -⟩ := mid_leaf8 (f' := recFrame) (o := 8) (lim := []) H hAr hM hS hA extra_nil .nil D.held hl hsp (by omega) hw rfl trivial h14
    exact ⟨hm, leaf_reg hl hg.1, ((leaf_reg hl hg.2.1).trans f40).trans hv.1.symm, Eq.trans (leaf_reg hl hg.2.2.1) hv.2.1.symm, Eq.trans (leaf_reg hl hg.2.2.2.1) hv.2.2.1.symm, Eq.trans (leaf_reg hl hg.2.2.2.2.1) hv.2.2.2.1.symm,
      ((leaf_reg hl hg.2.2.2.2.2.1).trans f216).trans hv.2.2.2.2.symm, leaf_reg hl hg.2.2.2.2.2.2,
      fun _ h ↦ absurd h (Nat.not_lt_zero _), Nat.zero_le _⟩
  have n0 : 0 < n := z1
  have rest : ∀ {st' : MachineState}, st'.pc = Host.addrOf (k + 3933) → CopyAt rt S σ T pool wp tb cell sc blocks ps m0 σ2 lines2 own' own st.data b G (laneStart w n idx i) n (idx i) v 0 st'.data →
      reg st'.data .rcx = rp + BitVec.ofNat 64 (8 * laneStart w n idx i) → reg st'.data .rdi = BitVec.ofNat 64 0 → reg st'.data .rdx = BitVec.ofNat 64 (8 * 0) → Reaches s0 st' → Go Z st' :=
    fun {st'} h1 h2 h3 h4 h5 hr' ↦ copy_rest H hAr hS hp D (J := 0) n0 (.inl rfl) cont h1 h2 h3 h4 h5 hr'
  refine mid_walk8 H hAr hM hS hp y57 hA extra_nil .nil hpc (us := [176, 368, 40, 7824, 216, 16, 224, 680, 360, 2592, 2600]) (os := []) rfl rfl (by decide) rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl
    ⟨hax, h13, hbp, hbx, h12, h15, trivial⟩ trivial trivial trivial ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ hr
    ⟨fun st' hl _ ↦ ?_, fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, trivial⟩
  · exact absurd ((and_same b).symm.trans (cond_zero hl.2.1.1)) h0
  · have hc := isT q16 hl.2.1.1
    exact copy_sixteen H hAr hS hp D cont (n / 16) 0 (by omega) (by omega) st' hl.2.2 (next hl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) ((leaf_reg hl rfl).trans cx) ((leaf_reg hl rfl).trans dx) (leaf_reg hl (v := .lit 0) rfl)
      ((leaf_reg hl (v := .var (1000 + 2592)) rfl).trans (f (2592, _) (List.mem_of_getElem? (i := 15) rfl))) hr'
  · have hc := isT q4 hl.2.1.2.2.1
    exact copy_four H hAr hS hp D cont (n / 4) 0 (by omega) (by omega) st' hl.2.2 (next hl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) ((leaf_reg hl rfl).trans cx) (leaf_reg hl (v := .lit 0) rfl)
      ((leaf_reg hl (v := .var (1000 + 2600)) rfl).trans (f (2600, _) (List.mem_of_getElem? (i := 16) rfl))) hr'
  · exact rest hl.2.2 (next hl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) ((leaf_reg hl rfl).trans cx) (leaf_reg hl (v := .lit 0) rfl) (leaf_reg hl (v := .lit 0) rfl) hr'
  · exact rest hl.2.2 (next hl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) ((leaf_reg hl rfl).trans cx) (leaf_reg hl (v := .lit 0) rfl) (leaf_reg hl (v := .lit 0) rfl) hr'


end

end

end ProverAsm.Whir.Rec.OpenFirst
