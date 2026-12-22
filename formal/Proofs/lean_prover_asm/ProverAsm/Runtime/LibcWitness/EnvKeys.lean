module

public import ProverAsm.Runtime.LibcWitness.Pool
meta import ProverAsm.Runtime.LibcWitness.Common

/-!
# `std::env::var` and the hash map's random keys meet their contracts

`getEnv_spec`: the witness's `var::inner` writes `Err(NotPresent)`, the words `1` and `2 ^ 64 - 1`,
at `out` (`wordAt_of_write`), and changes no other byte; the runtime's state is unchanged.

`randomKeys_spec`: the witness's `hashmap_random_keys` is `retq`.
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime

public section

/-- `var::inner`'s result, the 24 bytes at RDI. -/
@[expose] def sEnv : SState := init [24] [(.rdi, .ptr 0 0)]

section
set_option Elab.async false
sym_block e_ev0 := exec ev0 sEnv
sym_block e_ev1 := exec ev1 sRet
sym_block e_rk := exec rk sRet
end

variable [Host] {k S : Nat}

/-- **`std::env::var` of an absent name meets its contract**, for the witness's runtime: the
result is `Err(NotPresent)` whatever the name. -/
theorem getEnv_spec (hp : Placed libc k) (hdf : DfKept) : GetEnvSpec wrt S := by
  intro σ
  unfold GetEnvPost
  refine spec_df' hdf (fun _ h => h.2.2.2.2.2.2.2.2) fun m hm => ?_
  obtain ⟨hpre, -, -, -, hmo, hno, hout, hga, -⟩ := hm
  rw [show Kraken.label! envVarLabel = Host.addrOf (k + off 58) from lbl hp rfl]
  let out := reg m .rdi
  let env := Env.ofMachine m [(out, 24)]
  have hwf : env.WF := Env.wf_of ⟨⟨hmo, hno⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match env sEnv m := match_ofMachine ⟨rfl, trivial⟩
    ⟨by simp [Sym.eval, Env.base_ofMachine_eq]; rfl, trivial⟩ trivial trivial trivial
  refine exec_then (blk hp rfl (by simp [ev0])) e_ev0 hwf (fun _ h => nomatch h) hm
    fun st1 hm1 hpc1 => ?_
  simp only [PcOk] at hpc1
  rw [nxt (i := 58) rfl] at hpc1
  have w1 : WordAt st1.data.dmem out 8 1 := by
    have := wordAt_of_write hm1 (r := 0) (o := 0) (n := 8) (v := .lit 1) rfl (by decide) (by find_write)
      (x := 1) (by simp [Sym.eval])
    simpa using this
  have w2 : WordAt st1.data.dmem (out + 8#64) 8 (2 ^ 64 - 1) :=
    wordAt_of_write hm1 (r := 0) (o := 8) (n := 8) (v := .lit 18446744073709551615) rfl (by decide)
      (by find_write) (by simp [Sym.eval])
  have hno' : out.toNat + 24 ≤ 2 ^ 64 := hno
  have hst : ∀ p, ¬ InRange out 24 p → st1.data.dmem.get? p = m.dmem.get? p := by
    intro p hp'
    rw [hm1.get?_mem0 hwf, Env.ofMachine_mem0]
    rintro ⟨w, hw', b, sz, hb, hb1, hb2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl <;> cases hb <;>
      exact hp' ((inRange_iff hno').mpr ⟨by simp at hb1 ⊢; omega, by simp at hb2 ⊢; omega⟩)
  have houtOwn : ∀ p, InRange out 24 p → ¬ σ.own p ∧ ¬ scratchRet m S p := by
    intro p hp'
    obtain ⟨e, hl⟩ := eq_add_of_inRange hp'
    rw [e]
    exact hout _ hl
  have hslot : ∀ i < 8, st1.data.dmem.get? (rspOf m + BitVec.ofNat 64 i) =
      m.dmem.get? (rspOf m + BitVec.ofNat 64 i) := fun i hi =>
    hst _ fun hr => (houtOwn _ hr).2 (slot_scratchRet hpre.1 hi)
  refine Eventually.mono (ret1 hp (i := 59) rfl (by simp [ev1]) e_ev1 rfl rfl rfl (by decide)
    hpc1 (stackOk_zero hpre.1) (Match.reg_eq hm hm1 rfl rfl) hslot)
    fun st2 ⟨h1, h2, h3, _, h5⟩ => ⟨h1, h2, σ, ⟨(Match.saved hm hm1 hwf rfl (by decide)).trans h5,
      wrt.inv_frame _ _ _ hpre.2.1 fun p hp' => by
        rw [h3, hst p fun hr => (houtOwn p hr).1 hp'],
      LiveApart.kept hpre.2.2.1 fun p hp' => by rw [h3]; exact hm1.kept hwf p hp',
      fun p hp' => by rw [h3, hst p fun hr => hp' (.inr (.inr (.inl hr)))], fun _ h => .inl h,
      GotSlots.frame hpre.2.2.2.2.1 fun l hl i hi => by rw [h3, hst _ (hga l hl i hi)]⟩,
      rfl, fun i hi => (hout i hi).1, by rw [h3]; exact w1, by rw [h3]; exact w2⟩

/-- **The hash map's random keys meet their contract**, for the witness's runtime. -/
theorem randomKeys_spec (hp : Placed libc k) (hdf : DfKept) : RandomKeysSpec wrt S := by
  intro σ m ⟨hpre, hd⟩
  rw [show Kraken.label! randomKeysLabel = Host.addrOf (k + off 60) from lbl hp rfl]
  exact Eventually.mono ((ret0 hp rfl (by simp [rk]) e_rk rfl rfl rfl (by decide)
    (st := ⟨m, _⟩) rfl (stackOk_zero hpre.1) rfl rfl).dfKept hdf)
    fun _ ⟨⟨h1, h2, h3, _, h5⟩, h6⟩ => .inl ⟨h1, h2, ⟨σ, rtPost_same hpre h5 h3 _, rfl⟩, h6.trans hd⟩

end

end ProverAsm.Runtime.LibcWitness
