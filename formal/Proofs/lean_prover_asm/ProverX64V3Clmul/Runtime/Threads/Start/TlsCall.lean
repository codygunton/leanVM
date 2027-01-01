import ProverX64V3Clmul.Runtime.Threads.Start.Run
import ProverAsm.P03.Stub

/-!
# A call of `__tls_get_addr` through the stub (threads, a thread's start)

`callq __tls_get_addr@PLT` is three steps of the start: the call instruction (`plt_callOk`), the stub
`__tls_get_addr@PLT`, an instruction of the program that jumps through the function's GOT slot (`stub_stepA`, land42's
`P03.plt_step`), and the library's step at glibc's `__tls_get_addr` (`TlsCalls`: `tls_at`, `tls_atom`). `plt_tls` chains
them as a run of the start's steps (`StepP`).
-/

namespace ProverAsm.Threads.Start
/-- The start's copy of the stub is the certificate's. -/
theorem tlsStub_eq : tlsStubCode = ProverAsm.P03.stubCode := rfl


open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
open ProverAsm.Threads.Lift (StepAt)

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop} {tb : BitVec 64}
  {F : BitVec 64 → Prop} {R : DataMem → DataMem → Prop} {Lg : G → Prop}
  {L : PoolLayout} {i : Nat} {box tp dp p wp np : BitVec 64} {nl num : Nat}
  {k j : Nat} {b : BitVec 64} {n : Nat} {rt : Runtime} {u : MachineState}
  {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat}

/-- **The stub `__tls_get_addr@PLT`, one instruction of the program** (land42's `P03.plt_step`; placed at `ks`):
from a state at its label whose `__tls_get_addr` GOT slot holds the function's address, it reads only the slot (kept
bytes, `Kp`), writes nothing, and goes to `__tls_get_addr` with the data unchanged: a step within `R` that reads
atomically. -/
theorem stub_stepA {ks : Nat} (hstub : Placed tlsStubCode ks) (hlib : LibOffProg lib) {Kp W' : BitVec 64 → Prop}
    (hy : StartHyp Call Lg R tp Kp W') (hgK : ∀ q, InRange (gotAddr "__tls_get_addr") 8 q → Kp q) {W : BitVec 64 → Prop}
    {s : MachineState} (hpc : s.pc = Kraken.label! "__tls_get_addr@PLT")
    (hw : WordAt s.data.dmem (gotAddr "__tls_get_addr") 8 (Kraken.label! "__tls_get_addr").toBitVec.toNat) :
    Lift.StepA lib Call Spawn tb F W (InRange (gotAddr "__tls_get_addr") 8) R Lg s
      (fun st ↦ st = ⟨s.data, Kraken.label! "__tls_get_addr"⟩) := by
  have e : Kraken.label! ("__tls_get_addr" ++ "@PLT") = Host.addrOf ks :=
    hstub.label (j := 0) (l := "__tls_get_addr@PLT") rfl
  have hprog : ProgPc s.pc := ⟨_, ks, 0, hstub, by decide, by rw [hpc, Nat.add_zero]; exact e⟩
  obtain ⟨m, pc⟩ := s
  simp only at hpc
  subst hpc
  refine Lift.stepA_of_acc (wl := []) (fun d₁ d₂ hR q hq ↦ (hy.keep d₁ d₂ hR q (hq.elim (hgK q) False.elim)).symm)
    (fun d₁ d₂ e₁ e₂ hR h₁ h₂ _ ↦ hy.wr (fun _ ↦ False) (fun _ h ↦ h.elim) .none d₁ d₂ e₁ e₂ hR h₁ h₂
      fun _ h ↦ h.elim) (fun _ h ↦ h.elim) (fun _ _ h ↦ h) (hlib.not_lib hprog)
    (Kraken.Effects.AllAcc.post (fun st hst ↦ ?_) (ProverAsm.P03.plt_step (tlsStub_eq ▸ hstub) hw))
  rw [hst, BitVec.ofNat_toNat, BitVec.setWidth_eq, Int64.ofBitVec_toBitVec]

/-- **A direct call of `__tls_get_addr` through the stub, from the site to its return**, as a run of the start's steps
from places `Ok`, at states of `Inv`, each reading within `StartRd`: the call instruction (`plt_callOk`, at the code's
places `Ok₀`), the stub (`stub_stepA`) and the library's step at `__tls_get_addr` (`tls_at`, `tls_atom`, `TlsCalls`).
RAX is the thread's block plus the offset in the `tls_index` at the site's RDI (kept, apart from the frame); the
thread's `errno` word may be written. `hStub` and `hLib` give the places and the guard's states at the stub and at
the library's entry. -/
theorem plt_tls {S' : SState} {off : BitVec 64} (hT : TlsCalls rt Call off) (hlib : LibOffProg lib)
    {Kp : BitVec 64 → Prop} (hy : StartHyp Call Lg R tp Kp (StartWr L i box tp wp num))
    {ks : Nat} (hstub : Placed tlsStubCode ks) (hp : Placed code k)
    (hw : run code jt cuts j (cPlt n 8) = some [⟨[], S', .call "__tls_get_addr@PLT" (j + 1)⟩])
    (hi : j ∉ cuts) (hc : CallLeaf S' 8) (hpc : u.pc = Host.addrOf (k + j)) (hs : SiteOk L i rt b n 8 u)
    (hf : Mapped u.data.dmem b n)
    (hslot : WordAt u.data.dmem (gotAddr "__tls_get_addr") 8 (Kraken.label! "__tls_get_addr").toBitVec.toNat)
    (hgf : ∀ q, InRange (gotAddr "__tls_get_addr") 8 q → ¬ InRange b n q)
    (hgK : ∀ q, InRange (gotAddr "__tls_get_addr") 8 q → Kp q)
    (hl : lib (Kraken.label! "__tls_get_addr"))
    (hsys : Kraken.label! "__tls_get_addr" ≠ Kraken.label! "syscall")
    (hspw : ∀ g (s : MachineState) g' st' o, s.pc = Kraken.label! "__tls_get_addr" → ¬ Spawn tb g s g' st' o)
    (hok : ∀ g, Lg g → Call.ok g) (hown : ∀ g q, StkOf L i q → ¬ Call.own g q) (hF : ∀ q, F q → ¬ StkOf L i q)
    (hD : ∀ q, InRange b n q → ¬ InRange (addrOf dtorsKeyLabel) 8 q)
    (hEo : ∀ g q, InRange (tb + off) 4 q → ¬ Call.own g q) (hEF : ∀ q, F q → ¬ InRange (tb + off) 4 q)
    (hidx : ∀ st, CallEnd k j b n 8 (Kraken.label! "__tls_get_addr") u st → ∀ g d, Lg g → R st.data.dmem d →
      Mapped d (reg u.data .rdi) 16 ∧ NoWrap (reg u.data .rdi) 16)
    (hidxK : ∀ q, InRange (reg u.data .rdi) 16 q → Kp q)
    (hiK : ∀ x < 8, Kp (reg u.data .rdi + 8#64 + BitVec.ofNat 64 x))
    (hiF : ∀ x < 8, ¬ InRange b n (reg u.data .rdi + 8#64 + BitVec.ofNat 64 x))
    {W : BitVec 64 → Prop} (hWs : ∀ q, StkOf L i q → W q) (hWe : ∀ q, InRange (tb + off) 4 q → W q)
    {Ok₀ Ok : Int64 → Prop} {Inv : MachineState → Prop}
    (hOk₀ : ∀ j', j' ∉ cuts → j' < code.length → Ok₀ (Host.addrOf (k + j'))) (hprog : ∀ pc, Ok₀ pc → ProgPc pc)
    (hok₀ : ∀ pc, Ok₀ pc → Ok pc) (hinv₀ : ∀ s, Ok₀ s.pc → Inv s)
    (hStub : ∀ st, CallEnd k j b n 8 (Kraken.label! "__tls_get_addr@PLT") u st → Ok st.pc ∧ Inv st)
    (hLib : ∀ st, CallEnd k j b n 8 (Kraken.label! "__tls_get_addr") u st → Ok st.pc ∧ Inv st)
    (hKi : KeptIn L i box tp dp p wp np nl num Kp := by exact KeptIn.b) :
    Eventually (StepP lib Call Spawn tb F W (StartRd L i box tp dp p wp np nl num) R Lg Ok Inv)
      (LibBack k j rt.budget u.data (StkOf L i) (InRange (tb + off) 4)
        fun m' ↦ (∀ r, calleeSaved r = true → reg m' r = reg u.data r) ∧ m'.df = false ∧
          (∀ q, StkOf L i q → (u.data.dmem.get? q).isSome → (m'.dmem.get? q).isSome) ∧
          reg m' .rax = tb + BitVec.ofNat 64 (wordOf u.data.dmem (reg u.data .rdi + 8#64) 8)) u := by
  have hcall := plt_callOk (Ok := Ok₀) hp hw hc (Nat.le_refl _) hpc hs.rsp hf hs.noWrap hOk₀ hi
  refine eventually_trans _ _ _ _ (Lift.eventually_rel (fun _ _ h ↦ h.mono (fun _ h ↦ h) (fun _ h ↦ h)
      (fun q h ↦ stk_rd (hs.frame q h)) (fun _ h ↦ h))
    (eventually_stepP_ok (W' := W) (wl := allAddrs) hlib hprog hy (fun q hq ↦ hKi.stk q (hs.frame q (hq.elim id id)))
      (fun q hq ↦ .inl (hs.frame q hq)) (.apart hD) (fun q _ ↦ Site.mem_allAddrs q)
      (fun q hq h ↦ hF q hq (hs.frame q h)) hok₀ hinv₀ hcall)) fun st h ↦ ?_
  -- the stub: its slot as at the site
  have hslot' : WordAt st.data.dmem (gotAddr "__tls_get_addr") 8 (Kraken.label! "__tls_get_addr").toBitVec.toNat :=
    DrainWalk.wordAt_tr hslot fun x hx ↦
      h.2.2.2.2.2.1 _ (hgf _ (LibcWitness.inRange_ofNat hx (by decide)))
  obtain ⟨hOkS, hInvS⟩ := hStub st h
  have hA := stub_stepA (lib := lib) (Call := Call) (Spawn := Spawn) (tb := tb) (F := F) (W := W) hstub hlib hy hgK h.1 hslot'
  refine .step st _ ⟨⟨hA.1, Lift.AtomAt.mono (fun _ h ↦ h) (fun q h ↦ .inl (hKi.sub q (hgK q h))) hA.2⟩, hOkS,
    hInvS⟩ fun st' hst' ↦ ?_
  subst hst'
  -- the library's step at `__tls_get_addr`
  have h' : CallEnd k j b n 8 (Kraken.label! "__tls_get_addr") u ⟨st.data, Kraken.label! "__tls_get_addr"⟩ :=
    ⟨rfl, h.2⟩
  obtain ⟨hOkL, hInvL⟩ := hLib _ h'
  refine .step _ _ ⟨⟨DrainWalk.stepAt_mono (fun st'' ⟨h1, h2, h3, h4, h5, h6, h7, d, hd, hrax⟩ ↦
      ⟨h1, h2, h3, h4, h5, h6, h7, hrax.trans (by
        rw [DrainWalk.wordOf_tr (d' := d) (d := u.data.dmem) fun x hx ↦
          (hy.keep _ _ hd _ (hiK x hx)).trans (h.2.2.2.2.2.1 _ (hiF x hx))])⟩)
        (tls_at hT hy hl hsys hspw hok hown hF hEo hEF hs h' (hidx _ h') hKi),
      tls_atom hT hy hs h' hl hidxK hWe hWs hKi⟩, hOkL, hInvL⟩ fun s' h'' ↦ .done s' h''

end

end ProverAsm.Threads.Start
