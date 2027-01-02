module

public import ProverAsm.Bus.X64.Products.Kit.Heap
import ProverAsm.Heavy

/-!
# Rust's allocator at a cut of `prove_products_with`

`rust_alloc_step`, `rust_realloc_step`: a call of `__rust_alloc` and of `__rust_realloc` at the alignment `8`, as `malloc_step` and `realloc_step` have the library's.
-/

namespace ProverAsm.Bus.X64.Products.Kit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.Products.RowText

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {n : Nat} {s0 st : MachineState} {R : MachineState → Prop} {G Gr : BitVec 64 → Prop} {L : List (Nat × Nat)}
  {old new own' kp : List (BitVec 64 × Nat)} {l : Label}
  (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
include H

/-- **`__rust_alloc(n, 8)`**: a refusal, or a block more. -/
theorem rust_alloc_step (hmal : RustAllocSpec rt Sr) (hSr : Sr + 3184 ≤ S) (h : KeptAt rt S σ T pool wp tb cell sc (depth m0 + 8) blocks W m0 σ' lines' own st.data) (hpc : st.pc = Kraken.label! rustAllocLabel)
    (hdi : (reg st.data .rdi).toNat = n) (hsi : (reg st.data .rsi).toNat = 8) (h0 : 0 < n) (hr : Reaches s0 st)
    (cont : ∀ st' σ'' own', (reg st'.data .rax = 0 ∧ own' = own ∧ Host.refuses ∨ reg st'.data .rax ≠ 0 ∧ (reg st'.data .rax).toNat % 8 = 0 ∧ own' = (reg st'.data .rax, n) :: own) →
      KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ'' lines' own' st'.data → After m0 rw s0 st rustAllocLabel [] own st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  refine rt_step H (hmal σ') hSr h hpc (fun h1 h2 ↦ ⟨h1, by omega, ⟨3, hsi⟩, h2⟩) hr fun m' ⟨⟨σ'', hp, hc, hh⟩, hdf⟩ ↦ ?_
  rw [hdi, hsi] at hc
  have hf : own.filter (· ∉ ([] : List (BitVec 64 × Nat))) = own := List.filter_eq_self.mpr fun _ _ ↦ by simp
  rcases hc with ⟨hx, hlv, why⟩ | ⟨hx, hha, hal, hlv⟩
  · refine ⟨σ'', fun _ ↦ False, fun _ ↦ False, [], [], own, [], hp, hh, hdf, fun b ↦ by rw [hlv]; simp, fun _ hb ↦ absurd hb List.not_mem_nil, fun _ hx ↦ hx.elim, fun _ hx ↦ hx.elim, fun _ hx ↦ hx.elim,
      fun _ hb ↦ absurd hb List.not_mem_nil, fun b hb ↦ .inl ⟨hb, List.not_mem_nil⟩, own_nodup h, fun st' e hk ha ↦ ?_⟩
    subst e
    exact cont st' σ'' own (.inl ⟨hx, rfl, why⟩) hk (hf ▸ ha)
  · refine ⟨σ'', fun _ ↦ False, fun _ ↦ False, [], [(reg m' .rax, n)], (reg m' .rax, n) :: own, [], hp, hh, hdf, fun b ↦ by rw [hlv]; simp [or_comm], fun _ hb ↦ absurd hb List.not_mem_nil, fun _ hx ↦ hx.elim,
      fun _ hx ↦ hx.elim, fun _ hx ↦ hx.elim, fun b hb q hq ↦ ?_, fun b hb ↦ (List.mem_cons.mp hb).elim (fun e ↦ .inr (List.mem_singleton.mpr e)) fun hb ↦ .inl ⟨hb, List.not_mem_nil⟩,
      cons_nodup hp.2.2.1 hlv (fun c hc ↦ h.own.live c hc) (own_nodup h), fun st' e hk ha ↦ ?_⟩
    · obtain rfl := List.mem_singleton.mp hb
      have := (hha.2.2 _ hq).1
      rw [eq_add_off] at this
      exact this.imp_right fun hx ↦ .inl (hx.resolve_right id)
    · subst e
      exact cont st' σ'' _ (.inr ⟨hx, hal, rfl⟩) hk (hf ▸ ha)

/-- **`__rust_realloc(b, 8, n)`** of the held block `b`: a refusal, or a block of `n` bytes in its place that has its first bytes. -/
theorem rust_realloc_step (hre : RustReallocSpec rt Sr) (hSr : Sr + 3184 ≤ S) (h : KeptAt rt S σ T pool wp tb cell sc (depth m0 + 8) blocks W m0 σ' lines' own st.data) {b : BitVec 64 × Nat} (hb : b ∈ own)
    (hpc : st.pc = Kraken.label! rustReallocLabel) (hdi : reg st.data .rdi = b.1) (hsi : (reg st.data .rsi).toNat = b.2) (hdx : (reg st.data .rdx).toNat = 8) (hcx : (reg st.data .rcx).toNat = n) (h0 : 0 < n) (hr : Reaches s0 st)
    (null : ∀ st' σ'', reg st'.data .rax = 0 → Host.refuses → KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ'' lines' own st'.data → After m0 rw s0 st rustReallocLabel [] own st' → Eventually (step1 Host.exe) R st')
    (cont : ∀ st' σ'', reg st'.data .rax ≠ 0 → (reg st'.data .rax).toNat % 8 = 0 → BytesAt st'.data.dmem (reg st'.data .rax) (bytesOf st.data.dmem b.1 (min b.2 n)) →
      KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ'' lines' ((reg st'.data .rax, n) :: own.filter (· ∉ [b])) st'.data → After m0 rw s0 st rustReallocLabel [] (own.filter (· ∉ [b])) st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have h1 := H.rsp
  have h2 := H.room
  have h3 := H.depth
  obtain ⟨hm, hw, hne, -, hpos, -⟩ := own_live h hb
  have hl := h.own.live b hb
  have hoff : ∀ i < b.2, ¬ scratchRet st.data Sr (b.1 + BitVec.ofNat 64 i) := fun i hi hx ↦ h.own_stk H hb (inRange_lt' hi) (stk_ret H (h.callee_ret H (by omega) (by omega) hx))
  have inb : ∀ q, InRange b.1 b.2 q → InRegions [b] q := fun q hq ↦ ⟨b, List.mem_cons_self, hq⟩
  have hf : own.filter (· ∉ ([] : List (BitVec 64 × Nat))) = own := List.filter_eq_self.mpr fun _ _ ↦ by simp
  refine rt_step H (hre σ') hSr h hpc (fun h1 h2 ↦ ⟨h1, by rw [hdi, hsi]; exact hl, by rw [hdi, hsi]; exact hm, by rw [hdi, hsi]; exact hw, by rw [hdi, hsi]; exact hoff, by omega, ⟨3, hdx⟩, h2⟩) hr fun m' ⟨⟨σ'', hc, hh⟩, hdf⟩ ↦ ?_
  rw [hdi, hsi, hdx, hcx] at hc
  rcases hc with ⟨hx, hp, hlv, why⟩ | ⟨hx, hp, hha, hal, hby, hlv⟩
  · refine ⟨σ'', fun _ ↦ False, fun _ ↦ False, [], [], own, [], hp, hh, hdf, fun b ↦ by rw [hlv]; simp, fun _ hb ↦ absurd hb List.not_mem_nil, fun _ hx ↦ hx.elim, fun _ hx ↦ hx.elim, fun _ hx ↦ hx.elim,
      fun _ hb ↦ absurd hb List.not_mem_nil, fun b hb ↦ .inl ⟨hb, List.not_mem_nil⟩, own_nodup h, fun st' e hk ha ↦ ?_⟩
    subst e
    exact null st' σ'' hx why hk (hf ▸ ha)
  · have he : ∀ c, c ∈ σ'.live.erase b ↔ c ∈ σ'.live ∧ c ≠ b := fun c ↦ ProverAsm.Transcript.X64Tier.mem_erase_iff_of_apart h.la.2.1 hpos
    refine ⟨σ'', _, _, [b], [(reg m' .rax, n)], (reg m' .rax, n) :: own.filter (· ∉ [b]), [], hp, hh, hdf, fun c ↦ ?_, fun b' hb' ↦ List.mem_singleton.mp hb' ▸ hb, fun q hq ↦ .inl (inb q hq),
      fun q hq _ ↦ inb q hq, inb, fun c hc q hq ↦ ?_, fun c hc ↦ (List.mem_cons.mp hc).elim (fun e ↦ .inr (List.mem_singleton.mpr e)) fun hc ↦ .inl (by simpa using hc),
      cons_nodup hp.2.2.1 hlv (fun c hc ↦ ?_) ((own_nodup h).filter _), fun st' e hk ha ↦ ?_⟩
    · rw [hlv, List.mem_cons, he]
      simp [or_comm]
    · obtain rfl := List.mem_singleton.mp hc
      have := (hha.2.2 _ hq).1
      rw [eq_add_off] at this
      exact this.imp_right fun hx ↦ hx.imp_right (inb q)
    · obtain ⟨h4, h5⟩ := List.mem_filter.mp hc
      exact (he c).mpr ⟨h.own.live c h4, by simpa using h5⟩
    · subst e
      exact cont st' σ'' hx hal hby hk ha

end

end ProverAsm.Bus.X64.Products.Kit

#guard_axioms ProverAsm.Bus.X64.Products.Kit.rust_alloc_step
#guard_axioms ProverAsm.Bus.X64.Products.Kit.rust_realloc_step
