module

public import ProverX64V3Clmul.Whir.Open.HeapWalk.Grow
import ProverX64V3Clmul.Whir.Open.HeapWalk.Give
import ProverAsm.Heavy

/-!
# The walk of a function that allocates: a call of `__rust_realloc`

`HAt.realloc`: the call with the block `(p, n0)` for `n` bytes, and the cut after it: refused, and all blocks are there, or a new block in its place with the first bytes of the old one.
-/

namespace ProverX64V3Clmul.Whir.Open.HeapWalk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64 (InRegions)

public section

variable [Host] {x : Fx} {k : Nat} {A B : Cut2} {new kp : List (BitVec 64 × Nat)} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}

/-- **A call of `__rust_realloc`** with the block `(p, n0)`; `kp` are the other blocks, and the cut's regions are parts of them. -/
theorem HAt.realloc (h : HAt x k A new P g st) (hx : Ok x) {S : SState} (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call rustReallocLabel i))
    {S0 : Nat} (hlib : RustReallocSpec x.rt S0) (hS : S0 + x.F ≤ x.S) (hs : S.reg .rsp = some (.ptr 0 0)) {p : BitVec 64} {n0 n : Nat} (hc : (p, n0) ∈ new) (hrdi : reg st1.data .rdi = p)
    (hrsi : (reg st1.data .rsi).toNat = n0) (hrdx : PowTwo (reg st1.data .rdx).toNat) (hrcx : (reg st1.data .rcx).toNat = n) (h0 : 0 < n) (hk : ∀ y, y ∈ kp ↔ y ∈ new ∧ y ≠ (p, n0)) (hRk : Regs x A kp g) (hi : B.i = i)
    {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {lim : List (Nat × Nat × Nat)} (hok : callC x.F σ res A B S lim [] = true) {P' : List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop}
    (hB : ∀ (d2 : MachineData) new', Hp x new' d2 → (reg d2 .rax = 0 ∧ new' = new ∨ reg d2 .rax ≠ 0 ∧ new' = (reg d2 .rax, n) :: kp ∧ (∀ y ∈ kp, y ≠ (reg d2 .rax, n)) ∧
        (∀ j < min n0 n, d2.dmem.get? (reg d2 .rax + BitVec.ofNat 64 j) = st1.data.dmem.get? (p + BitVec.ofNat 64 j)) ∧ Same x kp st.data.dmem d2.dmem (fun q ↦ InLim (A.envAt k g st.data) lim q ∨ InRange p n0 q) ∧
        Same x new st.data.dmem st1.data.dmem (InLim (A.envAt k g st.data) lim)) →
      Regs x B new' (gC σ res [] (A.envAt k g st.data) d2) ∧ AliasOk k B (gC σ res [] (A.envAt k g st.data) d2) d2 ∧ P' new' (gC σ res [] (A.envAt k g st.data) d2) d2) :
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ new', HAt x k B new' (P' new') (gC σ res [] (A.envAt k g st.data) st2.data) st2) st1 := by
  have hok' := hok
  simp only [callC, Bool.and_eq_true] at hok'
  obtain ⟨hp1, hl⟩ := h.leaf hx hm (by have := hok'.1.1.1; simp only [callOk2, Bool.and_eq_true] at this; exact this.1.1.1.1.2)
    (by simpa only [List.all_eq_true, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, Nat.ble_eq] using hok'.1.2)
  obtain ⟨⟨σr, hh⟩, hdf⟩ := id hp1
  have hr := h.rsp hm hs
  obtain ⟨c1, c2⟩ := hx.callee hr hS hh hdf
  have hlv := hh.mem_live hc
  have hsub : ∀ y ∈ kp, y ∈ new := fun y hy ↦ ((hk y).mp hy).1
  have hoff : ∀ q, InRange p n0 q → (¬ x.Fr q ∧ ¬ x.Rd q) ∧ ¬ x.St q ∧ ∀ y ∈ kp, ¬ InRange y.1 y.2 q := fun q hq ↦ by
    have := hx.base_off (hp1.byte hc hq).2
    exact ⟨⟨fun hf ↦ this.1 (.inl (hx.fr hf)), this.2⟩, this.1, fun y hy hq' ↦ hh.off_block (hh.mem_live (hsub y hy)) hlv ((hk y).mp hy).2 hq' hq⟩
  have hcl := hh.rtAt.2.1.2.2 _ hlv
  refine (h.call hx hm hpc (Stp := fun _ ↦ False) (Qc := fun m m' ↦ (∃ σ', ((reg m' .rax = 0 ∧ RtPost x.rt S0 σr σ' (fun _ ↦ False) m m' ∧ σ'.live = σr.live) ∨
      (reg m' .rax ≠ 0 ∧ RtPostRel x.rt S0 σr σ' (InRange (reg m .rdi) (reg m .rsi).toNat) (InRange (reg m .rdi) (reg m .rsi).toNat) m m' ∧
        Handed S0 σr σ' (InRange (reg m .rdi) (reg m .rsi).toNat) m m' (reg m' .rax) (reg m .rcx).toNat ∧ (reg m' .rax).toNat % (reg m .rdx).toNat = 0 ∧
        BytesAt m'.dmem (reg m' .rax) (bytesOf m.dmem (reg m .rdi) (min (reg m .rsi).toNat (reg m .rcx).toNat)) ∧
        σ'.live = (reg m' .rax, (reg m .rcx).toNat) :: σr.live.erase (reg m .rdi, (reg m .rsi).toNat))) ∧ HoleKept m m') ∧ m'.df = false) (fun m hm ↦ (hlib σr m hm).mono fun _ h ↦ .inl h) (B := B) ⟨c1, by rw [hrdi, hrsi]; exact hlv, by rw [hrdi, hrsi]; exact hcl.1, by rw [hrdi, hrsi]; exact hcl.2.1, fun j hj hx' ↦ ?_, by omega, hrdx, c2⟩
    hi hok (kp := kp) hsub hRk (W := InRange p n0) (fun q hq ↦ .inr ?_) fun d2 hq ↦ ?_).mono fun _ h ↦ h.resolve_right id
  · rw [hrdi] at hx'
    exact (hoff _ (inRange_lt (hrsi ▸ hj))).2.1 (.inl ((hx.low hr hS).2 hx'))
  · obtain ⟨e1, e2, e3⟩ := hoff q hq
    refine ⟨e1.1, e1.2, fun r b' n' hr0 hb' hin ↦ ?_⟩
    rcases hRk.get r b' n' hr0 hb' with ⟨-, -, -, -, hR⟩ | ⟨-, ⟨-, -, hR⟩ | ⟨y, hy, hR⟩⟩ <;> obtain ⟨j, hj, rfl⟩ := exists_off (b := (b', n')) hin
    · exact e1.2 (hR j hj)
    · exact e2 (.inr (hR j hj))
    · exact e3 y hy (hR.in_ hj)
  · obtain ⟨⟨σ', ha, -⟩, hdf'⟩ := hq
    rw [hrdi, hrsi, hrcx] at ha
    rcases ha with ⟨hq0, hpost, hlive⟩ | ⟨hq0, hpost, hh2, -, hb, hlive⟩
    · have hE := Eff.inplace hx hr hS hh hdf hpost hlive (fun _ h ↦ h.elim) (fun _ h ↦ h.elim) hdf'
      have hE := hE.less (W' := InRange p n0) hsub fun _ h ↦ h.elim
      obtain ⟨r1, r2, r3⟩ := hB d2 new hE.hp (.inl ⟨hq0, rfl⟩)
      exact ⟨new, hE, r1, r2, fun _ ↦ r3⟩
    · have e : (fun q ↦ False ∨ InRegions [(p, n0)] q) = InRange p n0 := by funext q; simp [InRegions]
      have e2 : ProverAsm.Statement.TranscriptTier.InRegions [(p, n0)] = InRange p n0 := by funext q; simp [ProverAsm.Statement.TranscriptTier.InRegions]
      have e' : InRegions [(p, n0)] = InRange p n0 := by funext q; simp [InRegions]
      have hsw : Swapped x.rt S0 σr (fun _ ↦ False) [(p, n0)] (reg d2 .rax, n) st1.data d2 :=
        .of (by rw [e, e']; exact hpost) hh.rtAt.2.1 (fun c hc ↦ by obtain rfl := List.mem_singleton.mp hc; exact hlv) (.inr ⟨_, rfl⟩) hlive
          (.inr fun c hc ↦ by obtain rfl := List.mem_singleton.mp hc; rw [e2]; exact hh2) (fun _ h ↦ h.elim) hdf'
      obtain ⟨hE, hne⟩ := Eff.swap hx hr hS hh hdf hsw (kp := kp) (fun c hc' ↦ by obtain rfl := List.mem_singleton.mp hc'; exact hc) (fun y ↦ by rw [List.mem_singleton]; exact hk y) fun _ h ↦ h.elim
      rw [e] at hE
      have hsm : Same x kp st.data.dmem d2.dmem (fun q ↦ InLim (A.envAt k g st.data) lim q ∨ InRange p n0 q) := fun q hq hn ↦
        (hE.same q (.inr hq) fun h ↦ hn (.inr h)).trans (hl q (hq.imp_right (Or.imp_right fun ⟨c, h1, h2⟩ ↦ ⟨c, hsub c h1, h2⟩)) fun h ↦ hn (.inl h))
      obtain ⟨r1, r2, r3⟩ := hB d2 _ hE.hp (.inr ⟨hq0, rfl, hne, fun j hj ↦ bytes_moved hb (fun i hi ↦ hcl.1 i (by omega)) j hj, hsm, hl⟩)
      exact ⟨_, hE, r1, r2, fun _ ↦ r3⟩

end

#guard_axioms HAt.realloc

end ProverX64V3Clmul.Whir.Open.HeapWalk
