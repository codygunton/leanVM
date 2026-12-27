module

public import ProverAsm.Commit.X64.Absorb.OnceCut
public import ProverAsm.Commit.X64.Keep.Reanchor
public import ProverAsm.Bus.X64.Kit

/-!
# The return from `OnceLock::initialize` after a wait

At the cut after `Once::call` (`Absorb.InitBack`) other calls may change memory before this call goes on.

- `back_here`: from the cut with the memory changed to any `M'` that keeps `absorb`'s frame and `memcpy`'s GOT slot and
  has the builder's header as data memory, `initialize`'s last block returns, and `absorb` is at `cO` (`AtO`). The
  block reads the 8 bytes of its return address and writes nothing. Nothing is asked of other memory: not that it stays
  data memory, not the rows, not the flags or their values, not the runtime.
- `AtO`: `absorb` at `cO` in the memory there: the registers, the frame, the block and its shape, the direction flag.
  It says nothing of the `OnceLock`'s words.
- `AtO.to_cO`: what `absorb`'s steps from `cO` ask beyond that is `AbsorbPreW` at the memory there, for a builder that
  holds its flags. It is a premise. It needs the model's representation and the runtime's state after the wait: the
  flags' block that the header names is mapped, off the stack and none of the runtime's (`OnceAt`), and the runtime's
  invariant holds.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverAsm.Commit.X64.Absorb (AbsorbPreW Xa Xn PO fsz)
open ProverAsm.Commit.X64.Finish (AtF OutF)
open ProverAsm.Bus.X64.Coarsen (usize_known)

@[expose] public section

/-- **`absorb`, entered at `m1`, at `cO` in the memory there**: its call made again at that memory, only the direction
flag known, the ghosts those of the rows `xs` and of the block at `first` of the builder `st`. -/
def AtO [Host] (ka : Nat) (st : Builder) (first : Nat) (xs : List K) (m1 : MachineData) (s : MachineState) : Prop :=
  ∃ (Out : BitVec 64 → Prop) (Hc : (Nat → BitVec 64) → BitVec 64 → Prop) (g : Nat → BitVec 64),
    At2 ka { m1 with dmem := s.data.dmem } fsz Out Hc Absorb.cO (fun _ d => d.df = false) g s ∧
      Absorb.Shape st xs g ∧ Absorb.Block st first g

/-- `cO` reads no memory. -/
theorem cO_memFree : MemFree Absorb.cO := by decide +kernel

/-- `cO`'s words: the frame's (region `0`) and `memcpy`'s GOT slot (region `2`). -/
theorem cO_words : ∀ w ∈ Absorb.cO.words, (w.r = 0 ∧ w.off + w.n ≤ fsz + 8) ∨ (w.r = 2 ∧ w.off + w.n ≤ 8) := by
  decide +kernel

section
variable [Host] {rt : Runtime} {S lanes Sc ka ki : Nat} {σ0 : RtState} {st : Builder} {np up : BitVec 64}
  {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {first : Nat} {xs : List K}
  {m1 : MachineData} {s : MachineState}

/-- The regions of `cO`, from the machine's entry facts there. -/
theorem cO_regions {Out : BitVec 64 → Prop} {Hc : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {rel : Option (BitVec 64 → Prop)}
    (hA : At2 ka m1 fsz Out Hc Absorb.cO P g s rel) :
    Absorb.cO.regions g = [(rspOf m1 - BitVec.ofNat 64 fsz, fsz + 8), (reg m1 .rdi, 328), (gotAddr "memcpy", 8)] := by
  have h18 : g 18 = gotAddr "memcpy" := by
    rw [← Env.base_eq (show (Absorb.cO.envAt ka g s.data).regions[2]? = some (g 18, 8) from rfl)]
    exact hA.m.labels _ 2 rfl
  have h17 : g 17 = rspOf m1 - BitVec.ofNat 64 fsz := by rw [← hA.fixed.base, BitVec.add_sub_cancel]
  show [(g 17, fsz + 8), (g 5, 328), (g 18, (8 : Nat))] = _
  rw [h17, h18, show (5 : Nat) = Reg64.rdi.idx from rfl, hA.fixed.regs .rdi]

/-- **From the cut after `Once::call`, in any memory `M'`** that keeps `absorb`'s frame (`hfr`) and `memcpy`'s GOT slot
(`hgot`) and has the builder's header as data memory (`hhdr`): `initialize` returns to `absorb` at `cO`, each step
reading only `initialize`'s return address and writing nothing. -/
theorem back_here (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    {X Y : BitVec 64 → Prop} (hs : Absorb.InitBack rt S Sc σ0 m1 X Y st fp done first xs ka ki s) {M' : DataMem}
    (hfr : ∀ i < fsz + 8, M'.get? (rspOf m1 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 i) =
      s.data.dmem.get? (rspOf m1 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 i))
    (hgot : ∀ i < 8, M'.get? (gotAddr "memcpy" + BitVec.ofNat 64 i) =
      s.data.dmem.get? (gotAddr "memcpy" + BitVec.ofNat 64 i))
    (hhdr : Mapped M' (reg m1 .rdi) 328) :
    Eventually (step1Acc (InRange (rspOf m1 - BitVec.ofNat 64 fsz) 8) (fun _ ↦ False) Host.exe)
      (fun s' ↦ s'.data.dmem = M' ∧ AtO ka st first xs m1 s') ⟨{ s.data with dmem := M' }, s.pc⟩ := by
  obtain ⟨n, mi, hc, hpre, hbk, hres⟩ := hs
  have hrun := OnceInit.back_ret hpi (st := ⟨{ s.data with dmem := M' }, s.pc⟩)
    (ProverX64V3Clmul.Runtime.StackOk.mono hpre.1.1 (Nat.zero_le _)) hbk.1 hbk.2.1 fun i hi ↦ by
      show M'.get? _ = _
      rw [← hbk.ret_byte hpre i hi, hc.rsp]
      exact hfr i (by omega)
  rw [hc.rsp] at hrun
  refine hrun.monoR fun s' ⟨hpc, hrsp, hsv, hdf, hd⟩ ↦ ⟨hd, ?_⟩
  replace hd : s'.data.dmem = M' := hd
  -- the same return in the memory of the cut is one in `initialize`'s contract
  obtain ⟨g, hA⟩ := hres ⟨{ s'.data with dmem := s.data.dmem }, s'.pc⟩
    (hbk.ret_of hpc (hrsp.trans (by rw [hc.rsp])) hsv hdf rfl)
  have hreg := cO_regions hA
  have hE : (Absorb.cO.envAt ka g { s'.data with dmem := s.data.dmem }).regions = Absorb.cO.regions g := rfl
  have hb0 : (Absorb.cO.envAt ka g { s'.data with dmem := s.data.dmem }).regions[0]? =
      some (rspOf m1 - BitVec.ofNat 64 fsz, fsz + 8) := by rw [hE, hreg]; rfl
  have hret : word M' (rspOf m1) = g 16 := by
    have hu := usize_known hA.m hA.m hb0 (off := fsz) (v := .var 16) (by decide) (by decide) (fun _ _ ↦ rfl)
    have hu' := ProverAsm.Bus.X64.UsizeAt.of_eq (d' := M') hu fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hfr _ (by omega)
    rw [BitVec.sub_add_cancel] at hu'
    rw [ProverAsm.Bus.X64.word_of_usizeAt hu', BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  have hB := At2.reanchor hA cO_memFree (d' := M') (H' := fun _ _ ↦ True) (P' := fun _ d ↦ d.df = false)
    (Out' := fun a ↦ ¬ InRegions (Absorb.cO.regions g) a) (fun r b n hb i hi ↦ ?_) (fun w hw i hi ↦ ?_) hret
    (fun r b n hb _ i hi h ↦ h ⟨_, List.mem_of_getElem? hb, ProverAsm.Runtime.inRange_add hi⟩)
    (fun r hr ↦ by cases hr) hA.p.1
  · have e : (⟨{ { s'.data with dmem := s.data.dmem } with dmem := M' }, s'.pc⟩ : MachineState) = s' := by rw [← hd]
    rw [e] at hB
    rw [← hd] at hB
    exact ⟨_, _, g, hB, hA.p.2.1, hA.p.2.2.1⟩
  · -- the regions are data memory
    have hmap := hA.wf.mapped r b n (by rw [hE]; exact hb) i hi
    rw [hreg] at hb
    match r, hb with
    | 0, hb => cases hb; rw [hfr i hi]; exact hmap
    | 1, hb => cases hb; exact hhdr i hi
    | 2, hb => cases hb; rw [hgot i hi]; exact hmap
    | _ + 3, hb => simp at hb
  · -- the cut's words
    rcases cO_words w hw with ⟨hr, hn⟩ | ⟨hr, hn⟩
    · rw [hr, Env.base_eq hb0]; exact hfr _ (by omega)
    · rw [hr, Env.base_eq (b := gotAddr "memcpy") (n := 8) (by rw [hE, hreg]; rfl)]; exact hgot _ (by omega)

/-- **`absorb`'s own state at `cO` from the memory there**: given `absorb`'s precondition at that memory, the runtime at
`σ`, for a builder `st'` of the same leaves that holds its flags `fl`, the facts `PO` that the steps from `cO` ask hold
there. -/
theorem AtO.to_cO (hs : AtO ka st first xs m1 s) (hS : fsz ≤ S) {st' : Builder} {σ : RtState} {fl : BitVec 64 × Nat}
    (hst : st'.leaves = st.leaves ∧ st'.cut = st.cut ∧ st'.numLeaves = st.numLeaves)
    (h : AbsorbPreW rt S lanes σ st' np up ups (some fl) done first xs { m1 with dmem := s.data.dmem }) :
    let m := { m1 with dmem := s.data.dmem }
    ∃ g, AtF ka m fsz σ S (Xa m st' np up ups (some fl)) Absorb.cO
      (PO rt S σ m (Xa m st' np up ups (some fl)) (Xn m st' np up ups) st' (some fl) done first xs) g s
      (rtRel σ.own) := by
  obtain ⟨Out, Hc, g, hA, hsh, hbl⟩ := hs
  have hrt := Absorb.apre_rt h
  have hreg := cO_regions hA
  have hsh' : Absorb.Shape st' xs g := by unfold Absorb.Shape at hsh ⊢; rwa [hst.1, hst.2.1]
  have hbl' : Absorb.Block st' first g := by unfold Absorb.Block at hbl ⊢; rwa [hst.2.2]
  refine ⟨g, (At2.reanchor hA cO_memFree (d' := s.data.dmem) (H' := fun _ _ ↦ False)
    (Out' := OutF σ S fsz { m1 with dmem := s.data.dmem } (Xa { m1 with dmem := s.data.dmem } st' np up ups (some fl)))
    (fun r b n hb i hi ↦ hA.wf.mapped r b n hb i hi) (fun _ _ _ _ ↦ rfl) hA.fixed.ret.symm (fun r b n hb _ i hi ↦ ?_)
    (fun r hr ↦ by cases hr) (P' := PO rt S σ { m1 with dmem := s.data.dmem }
      (Xa { m1 with dmem := s.data.dmem } st' np up ups (some fl)) (Xn { m1 with dmem := s.data.dmem } st' np up ups)
      st' (some fl) done first xs) ?_).toRel⟩
  · rw [hreg] at hb
    exact (Finish.RegOk.facts hrt hS (fun a ↦ Absorb.xa_off h) (Absorb.aregs_ok h (List.mem_of_getElem? hb)) hi).2
  · -- the flags that the builder holds
    obtain ⟨f, nf⟩ := fl
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlast⟩ := Absorb.apre_b h
    obtain ⟨w0, u288, u296, hmapf⟩ := hlast
    obtain ⟨hoff, hown⟩ := Absorb.aRs_off h (r := (f, nf)) (by simp [Absorb.aRs, builderRegions])
    refine ⟨hA.p, hsh', hbl', ⟨σ, (f, nf), ⟨hrt.2.1, hrt.2.2.1, hrt.2.2.2.2.1, fun a ha ↦ .inl ha⟩,
      ⟨fun _ h ↦ h, rfl, rfl⟩, ⟨?_, u288, ?_, hmapf⟩, hoff.1, fun i hi ↦ ?_, (fun h ↦ by cases h),
      fun f' hf' ↦ Option.some.inj hf'⟩, fun _ _ _ ↦ rfl⟩
    · show WordAt _ (reg m1 .rdi + BitVec.ofNat 64 288 + BitVec.ofNat 64 16) 4 0
      rw [BitVec.add_assoc]; exact w0
    · show UsizeAt _ (reg m1 .rdi + BitVec.ofNat 64 288 + BitVec.ofNat 64 8) nf
      rw [BitVec.add_assoc]; exact u296
    · have hXf : Xa { m1 with dmem := s.data.dmem } st' np up ups (some (f, nf)) (off f i) :=
        ⟨(f, nf), by simp [builderRegions], ProverAsm.Runtime.inRange_add hi⟩
      obtain ⟨-, b, -, -, hv, -⟩ := Absorb.apre_flags h
      exact ⟨.inr (.inr hXf), hown i hi, Absorb.xa_off h hXf, hv i hi⟩

end

end

#guard_axioms back_here
#guard_axioms AtO.to_cO

end ProverAsm.Commit.X64.Keep
