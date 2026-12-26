module

public import ProverAsm.Runtime.LibcWitness.Alloc
public import Bridge.ProverAsm.Statement.Runtime.Env
meta import ProverAsm.Runtime.LibcWitness.Common

/-!
# `std::env::var::inner` meets `DBG_PROF`'s contract

`envVarDbgProf_spec`: the witness's `var::inner` (`ev0` to `ev2`) stores the tag word `1` at RDI
(`ev0`, which also sets RAX to `2 ^ 63`), the niche word `2 ^ 63` at RDI plus 8 (`ev1`) and returns:
`Err(VarError::NotPresent)`. It writes the result's first 16 bytes only, so the runtime's state,
its memory, the live blocks and the hole are as they were.
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime

@[expose] public section

set_option Elab.async false

/-- The result's first word, the 8 bytes at RDI. -/
def sRes8 : SState := init [8] [(.rdi, .ptr 0 0)]

/-- The result's first two words, the 16 bytes at RDI. -/
def sRes16 : SState := init [16] [(.rdi, .ptr 0 0)]

sym_block e_ev0 := exec ev0 sRes8
sym_block e_ev1 := exec ev1 sRes16
sym_block e_ev2 := exec ev2 sRet

end

public section

/-- A byte `q` with `P q` is not among the `n` bytes from `a`, none of which has `P`. -/
theorem not_mem_of {P : BitVec 64 → Prop} {a q : BitVec 64} {n : Nat} (hno : a.toNat + n ≤ 2 ^ 64)
    (hP : ∀ i < n, ¬ P (a + BitVec.ofNat 64 i)) (hq : P q) :
    ¬ (a.toNat ≤ q.toNat ∧ q.toNat < a.toNat + n) := fun ⟨h1, h2⟩ => by
  have e : a + BitVec.ofNat 64 (q.toNat - a.toNat) = q := by bv_omega
  exact hP _ (by omega) (e ▸ hq)

variable [Host] {k S : Nat}

/-- **`std::env::var::inner` meets `DBG_PROF`'s contract** on the witness's runtime. -/
theorem envVarDbgProf_spec (hp : NativeRustcX64.Placed libc k) (hdf : DfKept) {B : Nat} : EnvVarDbgProfSpec (wrt B) S := by
  intro σ
  refine spec_df' hdf (fun _ h => h.2.2.1) fun m hm => ?_
  obtain ⟨hpre, -, -, -, -, -, -, hmap, hnw, hga, hres, -⟩ := hm
  have hstk0 := stackOk_zero hpre.1
  have hno : (reg m .rdi).toNat + 32 ≤ 2 ^ 64 := hnw
  rw [show Kraken.label! envVarLabel = Host.addrOf (k + off 68) from lbl hp rfl]
  -- `ev0`: the tag word `1`, RAX `2 ^ 63`
  let env0 := Env.ofMachine m [(reg m .rdi, 8)]
  have hwf0 : env0.WF := Env.wf_of ⟨⟨fun i hi => hmap i (by omega),
    by show (reg m .rdi).toNat + 8 ≤ 2 ^ 64; omega⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match env0 sRes8 m := match_ofMachine ⟨rfl, trivial⟩
    ⟨by simp [Sym.eval, Env.base_ofMachine_eq], trivial⟩ trivial trivial trivial
  refine exec_at (blk hp rfl (by simp [ev0])) e_ev0 hwf0 (fun _ h => nomatch h) rfl hm0
    fun st1 hm1 hpc1 => ?_
  simp only [PcOk] at hpc1
  rw [nxt (i := 68) rfl] at hpc1
  have hs1 : Saved m st1.data := Match.saved hm0 hm1 hwf0 rfl (by decide)
  have hsp1 : reg st1.data .rsp = rspOf m := Match.reg_eq hm0 hm1 rfl rfl
  have hdi1 : reg st1.data .rdi = reg m .rdi := Match.reg_eq hm0 hm1 rfl rfl
  have hrax1 : (reg st1.data .rax).toNat = 2 ^ 63 := by
    show (st1.data.regs.get64 .rax).toNat = _
    rw [hm1.regs .rax _ rfl]
    rfl
  have hw0 : WordAt st1.data.dmem (reg m .rdi) 8 1 := by
    have hb := hm1.bytesAt_write (r := 0) (o := 0) (n := 8) (b := reg m .rdi) (sz := 8) rfl
      (by omega) (fun i hi' => findWrite_head hi')
    simp only [BitVec.add_zero] at hb
    refine (congrArg (WordAt _ _ 8) ?_).mp (wordAt_of_byteOf hb)
    rfl
  have hst1 : ∀ p, ¬ ((reg m .rdi).toNat ≤ p.toNat ∧ p.toNat < (reg m .rdi).toNat + 8) →
      st1.data.dmem.get? p = m.dmem.get? p := by
    intro p hp'
    rw [hm1.get?_mem0 hwf0, Env.ofMachine_mem0]
    rintro ⟨w, hw', b, sz, hb, hb1, hb2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    subst hw'
    cases hb
    dsimp only at hb1 hb2
    exact hp' ⟨by omega, by omega⟩
  -- `ev1`: the niche word `2 ^ 63`
  let env1 := Env.ofMachine st1.data [(reg m .rdi, 16)]
  have hwf1 : env1.WF := Env.wf_of ⟨⟨fun i hi => hs1.2 _ (hmap i (by omega)),
    by show (reg m .rdi).toNat + 16 ≤ 2 ^ 64; omega⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm1' : Match env1 sRes16 st1.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨by simp [Sym.eval, Env.base_ofMachine_eq]; exact hdi1, trivial⟩ trivial trivial trivial
  refine exec_at (blk hp rfl (by simp [ev1])) e_ev1 hwf1 (fun _ h => nomatch h) hpc1 hm1'
    fun st2 hm2 hpc2 => ?_
  simp only [PcOk] at hpc2
  rw [nxt (i := 69) rfl] at hpc2
  have hs2 : Saved m st2.data := hs1.trans (Match.saved hm1' hm2 hwf1 rfl (by decide))
  have hsp2 : reg st2.data .rsp = rspOf m := (Match.reg_eq hm1' hm2 rfl rfl).trans hsp1
  have hw1 : WordAt st2.data.dmem (reg m .rdi + 8#64) 8 (2 ^ 63) := by
    have hb := hm2.bytesAt_write (r := 0) (o := 8) (n := 8) (b := reg m .rdi) (sz := 16) rfl
      (by omega) (fun i hi' => findWrite_head hi')
    refine (congrArg (WordAt _ _ 8) ?_).mp (wordAt_of_byteOf hb)
    show (st1.data.regs.get64 .rax).toNat = _
    exact hrax1
  have hst2 : ∀ p, ¬ ((reg m .rdi).toNat + 8 ≤ p.toNat ∧ p.toNat < (reg m .rdi).toNat + 16) →
      st2.data.dmem.get? p = st1.data.dmem.get? p := by
    intro p hp'
    rw [hm2.get?_mem0 hwf1, Env.ofMachine_mem0]
    rintro ⟨w, hw', b, sz, hb, hb1, hb2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    subst hw'
    cases hb
    dsimp only at hb1 hb2
    exact hp' ⟨by omega, by omega⟩
  -- memory: the result's first 16 bytes written, the rest as at the entry
  have hsame : ∀ p, ¬ ((reg m .rdi).toNat ≤ p.toNat ∧ p.toNat < (reg m .rdi).toNat + 16) →
      st2.data.dmem.get? p = m.dmem.get? p := fun p hp' =>
    (hst2 p fun h => hp' ⟨by omega, h.2⟩).trans (hst1 p fun h => hp' ⟨h.1, by omega⟩)
  have hw0' : WordAt st2.data.dmem (reg m .rdi) 8 1 := hw0.of_agree fun i hi =>
    hst2 _ fun h => by
      have e : (reg m .rdi + BitVec.ofNat 64 i).toNat = (reg m .rdi).toNat + i := by bv_omega
      omega
  have hno16 : (reg m .rdi).toNat + 16 ≤ 2 ^ 64 := by omega
  have hslot : ∀ i < 8, st2.data.dmem.get? (rspOf m + BitVec.ofNat 64 i) =
      m.dmem.get? (rspOf m + BitVec.ofNat 64 i) := fun i hi =>
    hsame _ (not_mem_of hno16 (fun j hj => (hres j (by omega)).2) (slot_scratchRet hpre.1 hi))
  refine Eventually.mono (ret1 hp (i := 70) rfl (by simp [ev2]) e_ev2 rfl rfl rfl (by decide)
    hpc2 hstk0 hsp2 hslot) fun st3 ⟨h1, h2, h3, _, h5⟩ => ⟨h1, h2, ?_⟩
  have hs3 : Saved m st3.data := hs2.trans h5
  have hsame3 : ∀ p, ¬ InRange (reg m .rdi) 32 p → st3.data.dmem.get? p = m.dmem.get? p :=
    fun p hp' => by
      rw [h3]
      exact hsame p fun h => hp' ((inRange_iff hno).mpr ⟨h.1, by omega⟩)
  refine ⟨σ, rtPost_frame hpre hs3 hs3.2
      ((wrt B).inv_frame σ m.dmem _ hpre.2.1 fun p ho => by
        rw [h3]
        exact hsame p (not_mem_of hno16 (fun j hj => (hres j (by omega)).1) ho))
      (fun p hp' => hsame3 p fun h => hp' (.inr (.inr (.inl h)))) hga,
    fun _ h => .inl h, rfl, fun p _ hu => ?_, by rw [h3]; exact hw0', by rw [h3]; exact hw1⟩
  rw [hsame3 p (not_inRange_of_unm hmap hu)]
  exact hu

end

end ProverAsm.Runtime.LibcWitness
