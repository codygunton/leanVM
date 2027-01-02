module

import ProverAsm.Runtime.X64.CallRuleTac
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Push
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Rt
public import ProverX64V3Clmul.Shim.ProgramNew.Err.Facts
public import ProverAsm.Heavy

/-!
# A call of `malloc` from the blocks loop

`malloc_call`: at a leaf of a walk from a cut `A` of the blocks loop, the function holding the
extra blocks `ex` (`BlkG`), a call of `malloc(n)` (`MallocSpec`) returns to the cut `B`, its result
the ghost `j`. The function then holds `ex` and the new block (none if the result is `0`), whose
bytes `ex`'s keep.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End hiding arrayBlocks bucketBlocks bytecodeBlocks hintsBlocks rhintBlocks
open ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Isa.ProgramNew
open ProverX64V3Clmul.Shim.ProgramNew.Coll (AgreeBlks)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

set_option Elab.async false

@[expose] public section

/-- The block `malloc` handed out at `p` (none for `0`). -/
def newBlk (p : BitVec 64) (n : Nat) : List HeapBlock := if p = 0 then [] else [(p, n)]

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- **A call of `malloc(n)` from the blocks loop**: from cut `A` (the base regions, then regions
inside the extra blocks `ex`), the call at a walk's leaf returns to `B` (no new region), the result
in ghost `j`; the function holds `ex` and the new block (`newBlk`), `ex`'s bytes kept. -/
theorem malloc_call (hr : r.Ok rt S) (hS : fsz ≤ S) {Sc : Nat} (hSc : Sc + fsz ≤ S)
    (hmal : MallocSpec rt Sc) {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop}
    {cj : Nat} {ex : List HeapBlock} {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S A P g st) (hb : BlkG rt r cj ex g st.data) (hrs : A.rs.take 11 = baseRs)
    (hlab : A.labels = labsIdx)
    (hext : ∀ q b m, 11 ≤ q → (A.regions g)[q]? = some (b, m) → ∀ i < m,
      InRegions ex (b + BitVec.ofNat 64 i))
    {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt r.k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt r.k g st.data) r.k st1 (.call "malloc" B.i)) {n : Nat} (hn : 0 < n)
    (hn64 : n < 2 ^ 64) (hrdi : Sy.reg .rdi = some (.lit n)) (hrsp : Sy.reg .rsp = some (.ptr 0 0))
    (hw : writesWithin Sy [(0, 0, fsz)] = true) {σc : List (Nat × Sym)} {j p : Nat}
    (hok : callOk2 σc [(.rax, j)] [] A B p Sy [(0, 0, fsz)] [] [] = true)
    (hcov : (A.dirty ++ [(0, 0, fsz)]).all (covered σc [j] A B) = true)
    (hp : B.rs.length ≤ p) (hal : B.aliases = []) (hbd : B.bounds = [])
    (hP : ∀ d2 : MachineData,
      BlkG rt r cj (ex ++ newBlk (gC σc [(.rax, j)] [] (A.envAt r.k g st.data) d2 j) n) g d2 →
      AgreeBlks ex st.data.dmem d2.dmem →
      (gC σc [(.rax, j)] [] (A.envAt r.k g st.data) d2 j = 0 → Host.refuses) →
      P' (gC σc [(.rax, j)] [] (A.envAt r.k g st.data) d2) d2) :
    Eventually (step1 Host.exe)
      (fun st2 ↦ r.At S B P' (gC σc [(.rax, j)] [] (A.envAt r.k g st.data) st2.data) st2) st1 := by
  obtain ⟨hpl, hpre⟩ := hr
  have hc0 : A.rs[0]? = some (17, fsz + 8) := by
    rw [← List.getElem?_take_of_lt (show 0 < 11 by decide), hrs]; rfl
  obtain ⟨hs1, hk01, hdf1⟩ := Chunk.leaf_mem ⟨hpl, hpre⟩ hS hA hc0 hm (.inl rfl) hw
  have hk1 : KeptRel (rtRel r.σ0.own) r.m0.dmem st1.data.dmem := hA.kept.trans hk01
  have hrt := hb.2.2.2.2.2.2.2.2.2.2.2
  have hag1 := Coll.RtIn.agree hpre hrt hs1 fun _ h => h
  obtain ⟨σ, hrtA⟩ := rtIn_iff.mp (Coll.RtIn.stack hpre hrt hs1 hk01 hdf1 fun _ h => h)
  have hrtA0 := hrtA
  obtain ⟨hdfσ, hrtσ, -, -, -, ⟨hnd, how⟩, hnf, -, -⟩ := hrtA0
  have hrsp1 := Err.rsp_call hA hc0 hm hrsp
  have hsc : ∀ a, scratch st1.data Sc a → scratchRet r.m0 S a := fun a h =>
    (Err.scratch_sub' hpre hSc hrsp1 h).1
  have hrdin : (reg st1.data .rdi).toNat = n := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]
    show (BitVec.ofNat 64 n).toNat = n
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  -- the call's footprint misses the function's blocks
  let Rc : BitVec 64 → Prop := fun a ↦ σ.own a ∨ scratch st1.data Sc a ∨ (fun _ ↦ False) a ∨
    (st1.data.dmem.get? a).isNone
  have hheld : ∀ x ∈ (g 31, 128 * r.prog.length) ::
      bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj ++ ex,
      ∀ t < x.2, ¬Rc (x.1 + BitVec.ofNat 64 t) := by
    intro x hx t ht h
    have hxl := (how x hx).2.1
    rcases h with h | h | h | h
    · exact hrtσ.2.1.1.1 x hxl t ht h
    · exact live_off_stack hpre hnf hxl ht (hsc _ h)
    · exact h
    · have := (hrtσ.2.1.1.2.2 x hxl).1 t ht
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have scratchOut : ∀ a, scratch st1.data Sc a → Out r.σ0 S r.m0 a ∨ Unm r.m0 a := by
    intro a h
    refine .inl (.inr ?_)
    obtain ⟨h1, h2⟩ := Err.scratch_sub' hpre hSc hrsp1 h
    unfold scratchRet at h1
    rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0] at h1
    rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
    omega
  refine At2.call hA hm hpc (hmal σ) ⟨rtPre_call hpre hSc hrtσ hk1 hrsp1, by rw [hrdin]; exact hn,
    by call_rule hdfσ⟩ rfl (σ := σc) (res := [(.rax, j)]) (resM := []) (p := p) (lim := [(0, 0, fsz)])
    (clim := []) (cp := []) (Rc := Rc) hok ?_
  rintro st2 ⟨⟨σ', hal'⟩, hdf2⟩
  rw [hrdin] at hal'
  let env := A.envAt r.k g st.data
  have hj : gC σc [(.rax, j)] [] env st2.data j = reg st2.data .rax := by simp [gC]
  have hpost := hal'.1
  -- the function's blocks agree
  have hagN : AgreeBlks ((g 31, 128 * r.prog.length) ::
      bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj ++ ex) st.data.dmem
      st2.data.dmem := fun x hx t ht =>
    (hpost.2.2.2.1 _ (hheld x hx t ht)).trans (hag1 x hx t ht)
  -- the runtime: the new block, if any
  have hrt2 : RtIn True rt r.σ0 r.m0 ((g 31, 128 * r.prog.length) ::
      bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj ++
        (ex ++ newBlk (gC σc [(.rax, j)] [] env st2.data j) n)) st2.data := by
    rw [hj]
    unfold newBlk
    split
    · rename_i h0
      rw [List.append_nil]
      have hlv : σ'.live = σ.live := by
        rcases hal'.2.1 with ⟨-, h, -⟩ | ⟨h, -⟩
        · exact h
        · exact absurd h0 h
      refine rtIn_iff.mpr ⟨σ', RtInAt.call hpre hrtA hpost hk1 hdf2 (fun _ h => h.elim) hsc
        (fun b hb _ => by rw [hlv]; exact hb) (fun b hb => .inl (by rw [← hlv]; exact hb))
        (fun b hb _ => hb) hnd (fun b hb => by rw [hlv]; exact (how b hb).2.1)
        (fun b hb hb' => absurd hb hb') hal'.2.2⟩
    · rename_i h0
      have := (RtInAt.alloc hpre hrtA hal' h0 hk1 hdf2 hsc).1
      rw [List.append_assoc] at this
      exact rtIn_iff.mpr ⟨σ', this⟩
  refine ⟨CallEff.of_rt hpost hk1 hrtσ.2.2 (fun a h => .inl (.inl h)) scratchOut (fun _ h => h.elim)
      (fun q b m hq i hi => hk01 _ (hA.wf.mapped q b m hq i hi)) (fun q b m hq i hi h => ?_),
    nofun, fresh2_none hp, by rw [hal]; nofun, by rw [hbd]; nofun, fun a h => ?_,
    hP st2.data (blkG_of hb (hagN.mono fun b hb => List.mem_append_left _ hb) hrt2)
      (hagN.mono fun b hb => List.mem_append_right _ hb)
      fun h0 => hal'.2.1.elim (·.2.2) fun h => absurd (hj.symm.trans h0) h.1⟩
  · -- a region's byte: none of the footprint
    rcases Nat.lt_or_ge q 11 with hlt | hge
    · obtain ⟨ho, hu, -, hsc'⟩ := Err.base_byte hpre hS hA hrs hlab hlt hq hi
      rcases h with h | h | h
      · exact (hrtσ.2.2 _ h).elim ho hu
      · exact hsc' (Err.scratch_sub' hpre hSc hrsp1 h)
      · exact h
    · obtain ⟨x, hx, hin⟩ := hext q b m hge hq i hi
      have hxN : x ∈ (g 31, 128 * r.prog.length) ::
          bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj ++ ex :=
        List.mem_append_right _ hx
      obtain ⟨t, ht, he⟩ := Coll.off_of_inRange (hrtσ.2.1.1.2.2 x (how x hxN).2.1).2.1 hin
      rw [he] at h
      exact hheld x hxN t ht (h.elim .inl fun h => .inr (h.elim .inl fun h => .inr (.inl h)))
  · rcases h with h | h
    · rw [List.append_nil] at h
      exact .inl (covered_all (gC_gok σc [(.rax, j)] [] env st2.data) hcov h)
    · exact .inr (.inl h)

end

end

#guard_axioms malloc_call

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins
