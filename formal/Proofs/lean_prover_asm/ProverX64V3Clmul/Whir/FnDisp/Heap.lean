module

public import ProverX64V3Clmul.Whir.Open.HeapWalk.Calls
public import ProverAsm.Runtime.X64.NullFrom
import all ProverX64V3Clmul.Whir.Open.HeapWalk.Calls

/-!
# The walk of a function that allocates: `__tls_get_addr`, and a refused `malloc` by its call

- `HAt.tls`: a walk's leaf at the call of `__tls_get_addr`, through its procedure linkage table entry.
- `nullFrom_malloc`: a run that is at the return of `malloc` with the answer `0`.
-/

namespace ProverX64V3Clmul.Whir.Open.HeapWalk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

public section

variable [Host] {x : Fx} {k : Nat} {A B : Cut2} {new : List (BitVec 64 × Nat)} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}

/-- `malloc`'s two answers. -/
theorem Got.cases {new new' : List (BitVec 64 × Nat)} {p : BitVec 64} {n : Nat} (h : Got new new' p n) : (p = 0 ∧ new' = new ∧ Host.refuses) ∨ (p ≠ 0 ∧ MallocAligned n p ∧ new' = (p, n) :: new) := 
  h.imp_right fun ⟨h1, h2, h3, _⟩ ↦ ⟨h1, h2, h3⟩

/-- **A call of `__tls_get_addr`** with a `tls_index` among the caller's bytes that the function reads, its offset `0`. -/
theorem HAt.tls (h : HAt x k A new P g st) (hx : Ok x) {S : SState} (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "__tls_get_addr@PLT" i)) {Stp : MachineState → Prop} {S0 : Nat} {tb : BitVec 64} (hlib : TlsGetAddrSpec x.rt S0 tb)
    (hplt : PltJmp "__tls_get_addr") (hS : S0 + x.F ≤ x.S) (hs : S.reg .rsp = some (.ptr 0 0)) {t : BitVec 64} (ht : reg st1.data .rdi = t) (hrd : ∀ q, InRange t 16 q → x.Rd q)
    (hnw : NoWrap t 16) (hz : WordAt x.m0.dmem (t + 8#64) 8 0) (hi : B.i = i) {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)}
    {lim : List (Nat × Nat × Nat)} (hok : callC x.F σ res A B S lim [] = true) {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hB : ∀ d2 : MachineData, reg d2 .rax = tb → Hp x new d2 → Same x new st.data.dmem d2.dmem (InLim (A.envAt k g st.data) lim) →
      Regs x B new (gC σ res [] (A.envAt k g st.data) d2) ∧ AliasOk k B (gC σ res [] (A.envAt k g st.data) d2) d2 ∧ P' (gC σ res [] (A.envAt k g st.data) d2) d2) :
    Eventually (step1 Host.exe) (fun st2 ↦ HAt x k B new P' (gC σ res [] (A.envAt k g st.data) st2.data) st2 ∨ Stp st2) st1 := by
  have hok' := hok
  simp only [callC, Bool.and_eq_true] at hok'
  obtain ⟨hp1, hl⟩ := h.leaf hx hm (by have := hok'.1.1.1; simp only [callOk2, Bool.and_eq_true] at this; exact this.1.1.1.1.2)
    (by simpa only [List.all_eq_true, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, Nat.ble_eq] using hok'.1.2)
  obtain ⟨⟨σr, hh⟩, hdf⟩ := id hp1
  have hr := h.rsp hm hs
  obtain ⟨c1, c2⟩ := hx.callee hr hS hh hdf
  have hin : ∀ i < 16, x.Rd (t + BitVec.ofNat 64 i) := fun i hi ↦ hrd _ (inRange_lt hi)
  have hw : WordAt st1.data.dmem (t + 8#64) 8 0 := hz.of_agree fun i hi ↦ by
    rw [show t + 8#64 + BitVec.ofNat 64 i = t + BitVec.ofNat 64 (8 + i) from shift_add t 8 i]
    exact hp1.read hx (hin _ (by omega))
  refine (h.call hx hm hpc (Stp := Stp) (Qc := fun m m' ↦ (∃ σ', RtPost x.rt S0 σr σ' (fun _ ↦ False) m m' ∧ σ'.live = σr.live ∧
      reg m' .rax = tb + BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + 8#64) 8) ∧ HoleKept m m') ∧ m'.df = false)
    (Pc := fun m ↦ RtPre x.rt S0 σr m ∧ Mapped m.dmem (reg m .rdi) 16 ∧ NoWrap (reg m .rdi) 16 ∧ CallRule m)
    (fun m hm ↦ Eventually.bindR (hplt m (hm.1.2.2.2.2.1.1 _ (by simp [runtimeSyms])).1) fun s e ↦ by subst e; exact (hlib σr m hm).mono fun _ h ↦ .inl h)
    ⟨c1, by rw [ht]; exact fun i hi ↦ (hp1.mapped (hx.rd _ (hin i hi)).1).2, by rw [ht]; exact hnw, c2⟩ hi hok (kp := new) (fun _ h ↦ h) h.regs (W := fun _ ↦ False) (fun _ h ↦ h.elim)
    (P' := fun n g d ↦ n = new ∧ P' g d) fun d2 hq ↦ ?_).mono fun st2 hst ↦ hst.imp_left fun ⟨n, h⟩ ↦ ?_
  · obtain ⟨⟨σ', hpost, hlv, hax, -⟩, hdf'⟩ := hq
    have hh' : Heap x.rt x.σ0 x.m0 x.St x.gv new [] σ' d2 :=
      hh.call hpost (fun _ h ↦ h) (fun q hq ↦ .inl (LibcWitness.scratch_scratchRet ((hx.low hr hS).1 hq).1)) (fun _ h ↦ h.elim) (fun _ h ↦ h.elim) (fun _ h ↦ h.elim)
        (fun b ↦ by rw [hlv]; exact hh.live b) hh.base hh.fresh fun _ h ↦ by cases h
    have hE : Eff x new new st1.data d2 fun _ ↦ False := Eff.rt hx hr hS hh hdf hpost hh' hdf' (fun _ h ↦ h) fun _ h ↦ h
    rw [ht, hw.2] at hax
    obtain ⟨b1, b2, b3⟩ := hB d2 (hax.trans (BitVec.add_zero _)) hE.hp fun q hq hn ↦ (hE.same q (.inr hq) id).trans (hl q hq hn)
    exact ⟨new, hE, b1, b2, fun _ ↦ ⟨rfl, b3⟩⟩
  · obtain ⟨rfl, h'⟩ := h.p
    exact { h with p := h' }

/-- **A run at the return of `malloc` with the answer `0`.** -/
theorem nullFrom_malloc {s0 c r : MachineState} (hc : Reaches s0 c) (hpc : c.pc = Kraken.Labels.label! "malloc") (hret : retOf c.data = r.pc) (hr : Reaches c r)
    (hsp : rspOf r.data = rspOf c.data + 8#64) (h0 : reg r.data .rax = 0) : NullFrom s0 "malloc" r := ⟨c, ⟨hc, hpc, hret⟩, hr, hsp, h0⟩

end

#guard_axioms HAt.tls

end ProverX64V3Clmul.Whir.Open.HeapWalk
