module

public import ProverAsm.Runtime.X64.Worker.LoopWait
public import Bridge.Elf.X64.BinaryBridge
public import Elf.X64.Linear
public import Kraken.X64.Parser
public meta import Kraken.X64.Parser

/-!
# A host for the wait loop, with a stub for `drain`

`host`: the `Host` that `mkX64Host` builds from two functions, the PINNED code of `worker_main` and a stub at `drain`'s
label that only returns, with the labels and the GOT slots that the loop's premises name. The layout is made up: it is
no linked program's. `stub_back`: on any host that places the stub, the call of `drain` comes back to the loop, so the
stub meets what the loop asks of `drain` (`drain_back`).
-/

namespace ProverAsm.Runtime.Worker.Loop

open NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverAsm.Runtime.Hrk
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_add_of_lt)
open ProverX64V3Clmul.Pool.Closure0Closure1Closure12 (code)

set_option Elab.async false

@[expose] public section

/-- A return. -/
def retCode : List Directive := ⸨prog| ret ⸩

/-- The stub: `drain`'s label and a return. -/
def stub : List Directive := .label "_RNvCsbEINLP2WzYj_8parallel5drain" :: retCode

/-- At its entry: region `0` the return address. -/
def stubS : SState := init [8] [(.rsp, .ptr 0 0)]

/-- The leaf of a return that changes no register but RSP, and no memory. -/
def returns (lv : List Leaf) : Bool :=
  lv.all fun lf ↦ lf.S.mem == [] && lf.S.reg .rsp == some (.ptr 0 8) && lf.stop == .ret (.load 0 0 8) &&
    [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].all fun r ↦ lf.S.reg r == some (.reg r)

/-- The host's functions, labels and slots. -/
def spec : X64ElfSpec where
  codeFns := [("worker_main", code), ("_RNvCsbEINLP2WzYj_8parallel5drain", stub)]
  rodataSecs := [(dtorsKeyLabel, List.replicate 16 0), (currentDtpoffLabel, List.replicate 8 0),
    (workerIdDtpoffLabel, List.replicate 8 0), (inTaskDtpoffLabel, List.replicate 8 0)]
  gotSyms := []
  hiddenSyms := []

/-- Where they are: every instruction, alignment and no-op 4 bytes long. -/
def lay : X64ElfLayout where
  codeAddrs := [0x10000, 0x20000]
  instrSizes := spec.codeFns.map fun f ↦ (f.2.filter NativeRustc.ElfWitness.sizedByLayout).map fun _ ↦ 4
  rodataAddrs := [0x900, 0x910, 0x920, 0x930]
  gotAddrs := runtimeSyms.zipIdx.map fun (l, j) ↦ (l, 0x100 + 8 * j)

theorem lay_structuralOk : lay.structuralOk spec = true := by
  apply structuralOk_of_linear <;> decide +kernel

end

sym_walk wStub := run stub [] [] 0 stubS

public section

section
variable [Host] {rt : Runtime} {Pk : PthreadKeys} {H : Hand Nat} {I : OneThread Nat → OneThread Nat → Prop}
  {M0 M : BitVec 64 → Prop} {σ1 : RtState} {d1 : DataMem} {c : OneThread Nat} {m0 : MachineData}
  {B k ks nT : Nat} {tb pool pk t num arr : BitVec 64}

/-- **The stub meets what the loop asks of `drain`**: from the call the worker is back at the loop's cut `205`. -/
theorem stub_back (hC : Ctx rt Pk H I M0 M d1 m0 tb pool pk t num arr nT k B) (hp : NativeRustcX64.Placed stub ks)
    (h : DrainAt rt Pk H I M0 σ1 d1 M m0 tb pool t num arr nT k c) :
    Runs rt Pk tb H I Any (LoopAt rt Pk H I M0 σ1 d1 M m0 tb pool t num arr nT k 205) c := by
  have hrsp : rspOf c.st.data = frameOf m0 128 := h.body.rsp.trans (BitVec.add_zero _)
  have hown : ∀ i < 8, M (rspOf c.st.data + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [hrsp]; exact frame_own hC.stk (by omega)
  have hf := frame_toNat hC.stk
  have hnw : NoWrap (rspOf c.st.data) 8 := by
    have := hC.stk.top
    have := hC.stk.le
    unfold NoWrap
    rw [hrsp]
    omega
  have hmap : Mapped c.st.data.dmem (rspOf c.st.data) 8 := fun i hi ↦ (h.ok.mem _ (.inl (hown i hi))).1
  have hwf : (Env.ofMachine c.st.data [(rspOf c.st.data, 8)] (fun _ ↦ 0) 0).WFRo := word_wf hmap hnw
  have hm : Match (Env.ofMachine c.st.data [(rspOf c.st.data, 8)] (fun _ ↦ 0) 0) stubS c.st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨(BitVec.add_zero _).symm, trivial⟩ trivial (bounds := []) trivial
      (aliases := []) trivial
  have hlv := show returns _ = true from (by decide +kernel : (run stub [] [] 0 stubS).any returns = true) |> fun h' ↦
    by rw [wStub] at h'; exact h'
  refine h.ok.walk hC.set hC.sh.stable hp wStub hwf (fun lf hlf ↦ ?_) (h.pc.trans (hp.label (j := 0) rfl)) hm rfl
    (fun r b n hb i hi ↦ ?_) (fun lf hlf ↦ ?_) fun lf hlf s hh _ c' hc' ha ↦ ?_
  · obtain rfl := List.mem_singleton.mp hlf
    exact trivial
  · rcases r with _ | r
    · cases hb
      exact ⟨.inl (hown i hi), fun _ ↦ hown i hi⟩
    · cases hb
  · obtain rfl := List.mem_singleton.mp hlf
    decide +kernel
  · have h1 := List.all_eq_true.mp hlv lf hlf
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h1
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h1
    have hd : s.data.dmem = c.st.data.dmem := hh.1.dmem_eq_ro hwf h1
    have hself := wordAt_self hmap
    have hpc : s.pc = retOf c.st.data := by
      have h5 := hh.2.2
      rw [h3] at h5
      refine (show s.pc = Int64.ofBitVec _ from h5).trans ?_
      rw [load_eval (BitVec.add_zero _) hself, retOf_eq_word, word_of_wordAt hself]
    have hr : RetOf (LibPost rt B c.rt (fun _ ↦ False) fun _ _ ↦ True) c.st.data s := by
      refine ⟨hpc, hh.1.regs .rsp _ h2, ⟨c.rt, ⟨⟨fun r hr ↦ ?_, fun p hp' ↦ by rw [hd]; exact hp'⟩, ?_, ?_,
        fun p _ ↦ by rw [hd], fun p hp' ↦ .inl hp', ?_, rfl, rfl⟩, fun p hp' ↦ .inl hp', rfl⟩,
        fun p _ hn ↦ by rw [hd]; exact hn, trivial, (hh.1.df.trans hm.df.symm).trans h.ok.df⟩
      · exact hh.1.regs r _ (h4 r (calleeSaved_mem hr))
      · rw [hd]; exact h.ok.rt.1
      · rw [hd]; exact h.ok.rt.2.1
      · rw [hd]; exact h.ok.rt.2.2
    exact .done _ (drain_back hC h hr ha hc')

end

/-- **The witness host.** -/
instance host : Host := mkX64Host spec lay lay_structuralOk

/-- The pinned `worker_main` is placed. -/
theorem host_main : ∃ k, NativeRustcX64.Placed code k := (X64ElfLayout.structuralOk_layout spec lay
    lay_structuralOk).1 0 (by decide)

/-- The stub is placed. -/
theorem host_stub : ∃ k, NativeRustcX64.Placed stub k := (X64ElfLayout.structuralOk_layout spec lay
    lay_structuralOk).1 1 (by decide)

theorem host_sec {i : Nat} (hl : i < spec.rodataSecs.length) :
    addrOf spec.rodataSecs[i].1 = BitVec.ofNat 64 (lay.rodataAddrs.getD i 0) := by
  have h := (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).2.1 i hl
  unfold addrOf
  rw [h]
  rfl

theorem host_key : addrOf dtorsKeyLabel = 0x900#64 := host_sec (i := 0) (by decide)
theorem host_cur : addrOf currentDtpoffLabel = 0x910#64 := host_sec (i := 1) (by decide)
theorem host_wid : addrOf workerIdDtpoffLabel = 0x920#64 := host_sec (i := 2) (by decide)
theorem host_itk : addrOf inTaskDtpoffLabel = 0x930#64 := host_sec (i := 3) (by decide)

/-- The runtime's GOT slots: the `j`-th of `runtimeSyms` at `0x100 + 8 j`. -/
theorem host_got : ∀ l ∈ runtimeSyms, (gotAddr l).toNat = 0x100 + 8 * runtimeSyms.idxOf l := by
  have h := (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).2.2
  have hc : ∀ l ∈ runtimeSyms, (Int64.ofNat ((lay.lookupGot l).getD 0)).toBitVec.toNat =
      0x100 + 8 * runtimeSyms.idxOf l := by decide +kernel
  have hs : ∀ l ∈ runtimeSyms, (lay.lookupGot l).isSome = true := by decide +kernel
  intro l hl
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hs l hl)
  unfold gotAddr
  rw [h l a ha]
  have := hc l hl
  rwa [ha, Option.getD_some] at this

end

end ProverAsm.Runtime.Worker.Loop
