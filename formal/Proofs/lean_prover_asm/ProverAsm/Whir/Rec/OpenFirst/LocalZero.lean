module

public import ProverAsm.Whir.Rec.OpenFirst.HashCalls
public import ProverAsm.Whir.Rec.Kit.Stage
public import ProverAsm.Model.Merkle.Leaf
import ProverAsm.Whir.Rec.OpenFirst.Groups
import ProverAsm.Whir.Rec.OpenFirst.FillRow
import ProverAsm.Whir.Rec.Kit.Entry
import ProverAsm.Whir.Rec.Kit.Cuts
import ProverAsm.Commit.X64.Merkle.Facts
import all ProverAsm.Whir.Rec.OpenFirst.GroupWalks
import ProverAsm.Heavy

/-!
# The openings of level 0: the zero blocks of the local tree's hasher (x86-64)

- `Mid.next`: what a stretch keeps, one piece more.
- `zero_blocks`: the loop at directive 3600 hashes the zero blocks of a row, from the zero state at 1168 to the state after them.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes)
open ProverAsm.Statement.Transcript (lanesBytes)
open LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Merkle (permuteTimes)
open ProverAsm.Whir.Rec.Kit ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverX64V3Clmul.KeccakGkr.RowsSums

set_option linter.unusedSectionVars false
set_option maxRecDepth 10000

public section

theorem lanes_le (s : KeccakState) : (lanesBytes s).length ≤ 200 := by
  have : (lanesBytes s).length = 200 := NativeProver.Transcript.length_lanesBytes s
  omega

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 mA mB m : MachineData} {lines lines' : Nat → BitVec 64 × Nat} {own own' R R' : List (BitVec 64 × Nat)} {L L' : List (Nat × Nat)} {f f' : Nat}

theorem frSame_within {d d' : DataMem} (h : FrSame m0 recFrame (recFrame + 8 + 8) L' d d') (hL : within L' L = true) : FrSame m0 recFrame (recFrame + 8 + 8) L d d' := h.mono hL

/-- **One piece more**: what stays from `mA` to `mB` and from there to `m`. -/
theorem Mid.next (h : Mid rt S σ T pool wp tb cell sc blocks ps m0 σ' lines own mA L R f mB) (h' : Mid rt S σ T pool wp tb cell sc blocks ps m0 σ'' lines' own' mB L' R' f' m) (hL : within L' L = true)
    (hR : ∀ b ∈ R, b ∈ R') : Mid rt S σ T pool wp tb cell sc blocks ps m0 σ'' lines' own' mA L R f' m :=
  ⟨⟨h'.kept, (h.frame.trans h'.frame).mono (List.all_eq_true.mpr fun r hr ↦ (List.mem_append.mp hr).elim (fun hr ↦ Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨r, hr, by simp⟩))) fun hr ↦ List.all_eq_true.mp hL r hr),
    h.same.trans (h'.same.sub hR)⟩, h'.r14.trans h.r14⟩

end

variable [Host] {rt : Runtime} {S : Nat} {σ σ1 : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 mA : MachineData} {own R : List (BitVec 64 × Nat)} {k : Nat} {lines : Nat → BitVec 64 × Nat} {s0 : MachineState} {Q : MachineState → Prop}

/-- There is the stack for a call of `keccak_f` from the body. -/
@[expose] def KeccakRoom (S : Nat) : Prop := ProverAsm.Statement.Keccak.keccakFStack + (recFrame + 8) ≤ S

theorem KeccakRoom.body {S : Nat} (h : KeccakRoom S) : recFrame + 8 ≤ S := Nat.le_trans (Nat.le_add_left _ _) h

/-- The registers that the local tree's code keeps over the zero blocks. -/
@[expose] def regs3 : List Reg64 := [.rbx, .r13, .r15]

theorem ptr1168 {es : List (BitVec 64 × Nat)} {A : Cut2} {g : Nat → BitVec 64} {d : MachineData} (hA : Mid8At m0 es A g) : (NativeRustcX64.Sym.ptr 0 1176).eval (A.envAt k g d) = fr m0 1168 := ptr8 hA 1168

/-- **The zero blocks are hashed**: from directive 3600 with `c` of the `N` blocks left and `i` done. -/
theorem zero_blocks (hp : Placed recCode k) (hkf : ProverAsm.Statement.Keccak.KeccakFSpec) (hn : KeccakRoom S)
    (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hR : ∀ b ∈ R, b = (a.ps, proverStateBytes) ∨ b ∈ own) {N : Nat} (hN : N < 2 ^ 32)
    (cont : ∀ st', st'.pc = Host.addrOf (k + 3606) → Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 σ1 lines own mA [(1168, 1368)] R recFrame st'.data → (∀ r ∈ regs3, reg st'.data r = reg mA r) →
      BytesAt st'.data.dmem (fr m0 1168) (lanesBytes (permuteTimes keccakF1600 N (Vector.replicate 25 0))) → Reaches s0 st' → Eventually (step1 Host.exe) Q st') :
    ∀ (c i : Nat) (_ : 0 < c) (_ : i + c = N) (st : MachineState), st.pc = Host.addrOf (k + 3600) →
      Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 σ1 lines own mA [(1168, 1368)] R recFrame st.data → (∀ r ∈ regs3, reg st.data r = reg mA r) → reg st.data .rbp = BitVec.ofNat 64 c →
      reg st.data .r12 = fr m0 1168 → BytesAt st.data.dmem (fr m0 1168) (lanesBytes (permuteTimes keccakF1600 i (Vector.replicate 25 0))) → Reaches s0 st → Eventually (step1 Host.exe) Q st := by
  have hfr : recFrame = 7816 := rfl
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hS8 : recFrame + 8 ≤ S := hn.body
  intro c
  induction c with
  | zero => intro i h; omega
  | succ c ih =>
    intro i _ hic st hpc hM hrg hbp h12 hs hr
    have hA : Mid8At m0 [] t00 (mg m0 st.data [] [BitVec.ofNat 64 (c + 1)] []) := rfl
    have hM0 := Mid.start (L := []) (R := R) hM.kept
    refine mid_walk8 H hAr hM0 hS8 hp x00 hA extra_nil .nil hpc (us := []) (os := []) rfl rfl rfl rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨hbp, h12.trans (ptr1168 hA).symm, trivial⟩ trivial trivial trivial ⟨rfl, trivial⟩ hr
      ⟨fun st1 hl1 hr1 ↦ ?_, trivial⟩
    obtain ⟨hM1, hx1⟩ := mid_leaf8 (f' := recFrame + 8) (o := 0) (lim := [(0, 0, 8)]) H hAr hM0 hS8 hA extra_nil .nil hR hl1 rfl (by omega) rfl rfl ⟨.inl ⟨rfl, by decide⟩, trivial⟩
    have hdi : reg st1.data .rdi = fr m0 1168 := (leaf_reg hl1 (v := .ptr 0 1176) rfl).trans (ptr1168 hA)
    have hs1 : BytesAt st1.data.dmem (fr m0 1168) (lanesBytes (permuteTimes keccakF1600 i (Vector.replicate 25 0))) :=
      (hM1.frame.fr (o := 1168) (n := 200) (by decide) (by decide)).bytes (lanes_le _) hs
    refine keccak_call hE hI htb hM1.kept hkf hn (by decide) hl1.2.2.1 hr1 hdi hs1 fun st2 hpc2 hk2 hf2 hs2 hsv2 hb2 hr2 ↦ ?_
    have hret1 : retOf st1.data = Host.addrOf (k + 3604) := hl1.2.2.2
    rw [hret1] at hpc2
    have hM2 : Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 σ1 lines own mA [(1168, 1368)] R recFrame st2.data :=
      (hM.next hM1 (by decide) fun _ h ↦ h).next (f := recFrame + 8) (L' := [(1168, 1168 + 200)]) (R' := (a.ps, proverStateBytes) :: own) ⟨⟨hk2, hf2, hs2⟩, hsv2 .r14 rfl⟩ (by decide) fun b hb ↦ List.mem_cons.mpr (hR b hb)
    have hbp2 : reg st2.data .rbp = BitVec.ofNat 64 (c + 1) := (hsv2 .rbp rfl).trans (leaf_reg hl1 (v := .var 18) rfl)
    have h122 : reg st2.data .r12 = fr m0 1168 := (hsv2 .r12 rfl).trans ((leaf_reg hl1 (v := .ptr 0 1176) rfl).trans (ptr1168 hA))
    have hrg2 : ∀ r ∈ regs3, reg st2.data r = reg mA r := fun r hr' ↦ by
      refine Eq.trans ?_ (hrg r hr')
      simp only [regs3, List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl | rfl
      · exact (hsv2 .rbx rfl).trans (leaf_reg hl1 (v := .reg .rbx) rfl)
      · exact (hsv2 .r13 rfl).trans (leaf_reg hl1 (v := .reg .r13) rfl)
      · exact (hsv2 .r15 rfl).trans (leaf_reg hl1 (v := .reg .r15) rfl)
    rw [← ProverAsm.Commit.X64.Merkle.permuteTimes_succ' keccakF1600] at hb2
    have hA2 : Mid8At m0 [] t04 (mg m0 st2.data [] [BitVec.ofNat 64 (c + 1)] []) := rfl
    have hM20 := Mid.start (L := []) (R := R) hM2.kept
    have q := nv_not (nv_eq (E := t04.envAt k (mg m0 st2.data [] [BitVec.ofNat 64 (c + 1)] []) st2.data) (b := .lit 0) (y := 0) (nv_sub (a := .var 18) (b := .lit 1) (x := c + 1) (y := 1) rfl rfl (by omega)) rfl (by omega) (by decide))
    refine mid_walk8 H hAr hM20 hS8 hp x04 hA2 extra_nil .nil hpc2 (us := []) (os := []) rfl rfl rfl rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨hbp2, h122.trans (ptr1168 hA2).symm, trivial⟩ trivial trivial trivial
      ⟨trivial, trivial, trivial⟩ hr2 ⟨fun st3 hl3 hr3 ↦ ?_, fun st3 hl3 hr3 ↦ ?_, trivial⟩
    all_goals
      obtain ⟨hM3, hx3⟩ := mid_leaf8 (f' := recFrame) (o := 8) (lim := []) H hAr hM20 hS8 hA2 extra_nil .nil hR hl3 rfl (by omega) rfl rfl trivial
      have hM3' := hM2.next hM3 (by decide) fun _ h ↦ h
      have hs3 : BytesAt st3.data.dmem (fr m0 1168) (lanesBytes (permuteTimes keccakF1600 (i + 1) (Vector.replicate 25 0))) :=
        (hM3.frame.fr (o := 1168) (n := 200) (by decide) (by decide)).bytes (lanes_le _) hb2
      have hrg3 : ∀ r ∈ regs3, reg st3.data r = reg mA r := fun r hr' ↦ by
        refine Eq.trans ?_ (hrg2 r hr')
        simp only [regs3, List.mem_cons, List.not_mem_nil, or_false] at hr'
        rcases hr' with rfl | rfl | rfl
        · exact leaf_reg hl3 (v := .reg .rbx) rfl
        · exact leaf_reg hl3 (v := .reg .r13) rfl
        · exact leaf_reg hl3 (v := .reg .r15) rfl
    · have hc := isT q hl3.2.1.1
      exact ih (i + 1) (by omega) (by omega) st3 hl3.2.2 hM3' hrg3 (leaf_reg hl3 (v := .bin .sub .W64 (.var 18) (.lit 1)) rfl |>.trans (nv_sub (x := c + 1) (y := 1) rfl rfl (by omega)))
        ((leaf_reg hl3 (v := .ptr 0 1176) rfl).trans (ptr1168 hA2)) hs3 hr3
    · have hc := isF q hl3.2.1.1
      have e : i + 1 = N := by omega
      rw [e] at hs3
      exact cont st3 hl3.2.2 hM3' hrg3 hs3 hr3

end

#guard_axioms zero_blocks

end ProverAsm.Whir.Rec.OpenFirst
