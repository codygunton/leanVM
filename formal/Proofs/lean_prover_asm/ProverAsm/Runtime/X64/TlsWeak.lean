module

public import ProverAsm.Runtime.X64.TlsPair
public import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Runtime.X64.CallRule

/-!
# The contract of `__tls_get_addr` without the return address's slot

`TlsGetAddrSpec` keeps the 8 bytes at the callee's RSP, which hold the return address: they are neither the callee's
scratch stack nor the runtime's memory. The linker's move does not write them. `TlsGetAddrWeak` is the contract with
any value in those bytes.

- `TlsGetAddrSpec.weak`: the contract gives the weaker one. `movRax_weak`: the state after the move meets it.
- `TlsGetAddrWeak.plt`: at the procedure linkage table entry.
- `At2.callSlot`: a call leaf of the symbolic cuts, from the weaker contract. The proof of the cut's facts from the
  contract stays as it is; what is added is that the facts do not depend on the slot.
-/

namespace ProverAsm.Runtime.TlsPair

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Runtime

@[expose] public section

/-- `Q` holds with some bytes in place of the return address's 8 bytes, at `m`'s RSP. -/
def SlotAny (m : MachineData) (Q : MachineData → Prop) (m' : MachineData) : Prop :=
  ∃ d, Q { m' with dmem := d } ∧ SameOutside d m'.dmem (InRange (rspOf m) 8) ∧ Kept d m'.dmem

/-- What `TlsGetAddrSpec` says of the return. -/
def TlsPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (tb : BitVec 64) (m m' : MachineData) : Prop :=
  (∃ σ', RtPost rt S σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live ∧
    reg m' .rax = tb + BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + 8#64) 8) ∧ HoleKept m m') ∧ m'.df = false

/-- What `TlsGetAddrSpec` asks. -/
def TlsPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ Mapped m.dmem (reg m .rdi) 16 ∧ NoWrap (reg m .rdi) 16 ∧ CallRule m

/-- **`TlsGetAddrSpec` with any value in the return address's slot after the return.** -/
def TlsGetAddrWeak [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) : Prop :=
  ∀ σ, Spec (Kraken.label! "__tls_get_addr") (TlsPre rt S σ) (fun m ↦ SlotAny m (TlsPost rt S σ tb m))

end

public section

/-- The return address's slot is in the call's stack. -/
theorem slot_ret {m : MachineData} {S : Nat} (h : StackOk m S) {p : BitVec 64} (hp : InRange (rspOf m) 8 p) :
    scratchRet m S p ∧ (m.dmem.get? p).isSome := by
  obtain ⟨hS, hw, hm⟩ := h
  have hr : InRange (rspOf m - BitVec.ofNat 64 S) (S + 8) p := by
    unfold InRange at hp ⊢
    have := (rspOf m).isLt
    have := p.isLt
    rw [BitVec.toNat_sub] at hp
    rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  refine ⟨hr, ?_⟩
  unfold InRange at hr
  have := hm _ hr
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

/-- The runtime's state across a write to bytes that are neither its own nor its GOT slots'. -/
theorem _root_.ProverAsm.Runtime.RtAt.off [Kraken.Labels] {rt : Runtime} {σ : RtState} {d d' : DataMem}
    {R : BitVec 64 → Prop} (h : RtAt rt σ d) (hs : SameOutside d d' R) (hk : Kept d d') (ho : ∀ p, R p → ¬ σ.own p)
    (hg : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ R (gotAddr l + BitVec.ofNat 64 i)) : RtAt rt σ d' :=
  ⟨rt.inv_frame σ _ _ h.1 fun p hp ↦ hs p fun hR ↦ ho p hR hp, LiveApart.of_kept h.2.1 hk,
    GotSlots.of_sameOutside h.2.2 hs hg⟩

theorem _root_.ProverAsm.Runtime.TlsGetAddrSpec.weak [Host] {rt : Runtime} {S : Nat} {tb : BitVec 64}
    (h : TlsGetAddrSpec rt S tb) : TlsGetAddrWeak rt S tb := fun σ m hm ↦
  (h σ m hm).mono fun st ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, st.data.dmem, h3, fun _ _ ↦ rfl, fun _ h ↦ h⟩

/-- `TlsGetAddrWeak` at the procedure linkage table entry. -/
theorem TlsGetAddrWeak.plt [Host] {rt : Runtime} {S : Nat} {tb : BitVec 64} (h : TlsGetAddrWeak rt S tb)
    (hplt : PltJmp "__tls_get_addr") (σ : RtState) :
    Spec (Kraken.label! "__tls_get_addr@PLT") (TlsPre rt S σ) (fun m ↦ SlotAny m (TlsPost rt S σ tb m)) :=
  Spec.plt hplt (by decide) (h σ) fun _ h ↦ h.1

/-- **The state after the linker's move meets the weaker contract's return**, from the state at the callee's entry. -/
theorem movRax_weak [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {m : MachineData} {A : BitVec 64}
    {ret : Int64} (hpre : RtPre rt (S + 8) σ m) (hdf : m.df = false) (tb : BitVec 64)
    (h0 : wordOf (called m A ret).dmem (A + 8#64) 8 = 0) :
    SlotAny (called m A ret) (TlsPost rt S σ tb (called m A ret)) (movRax m tb) := by
  obtain ⟨-, hd, σ', h1, h2, h3, h4⟩ := movRax_callPost hpre hdf tb A ret
  have hw : SameOutside m.dmem (called m A ret).dmem (InRange (rspOf m - 8#64) 8) := sameOutside_storeInt _ _ _
  refine ⟨_, ⟨⟨σ', h1, h2, ?_, h4⟩, hd⟩, ?_, fun p hp ↦ ?_⟩
  · rw [h3, rdi_called, h0]
    exact (BitVec.add_zero _).symm
  · rw [rspOf_called]
    exact fun p hp ↦ (hw p hp).symm
  · by_cases h : InRange (rspOf m - 8#64) 8 p
    · exact slot_mapped hpre h
    · exact (hw p h) ▸ hp

/-- **The weaker contract's return as the contract's, with other bytes in the slot**: `d` is the memory that the contract
gives, and the return's own differs from it only there. -/
theorem SlotAny.split [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {tb : BitVec 64} {m m' : MachineData}
    (h : SlotAny m (TlsPost rt S σ tb m) m') :
    ∃ d σ', RtPost rt S σ σ' (fun _ ↦ False) m { m' with dmem := d } ∧ σ'.live = σ.live ∧
      reg m' .rax = tb + BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + 8#64) 8) ∧
      HoleKept m { m' with dmem := d } ∧ m'.df = false ∧ SameOutside d m'.dmem (InRange (rspOf m) 8) ∧ Kept d m'.dmem :=
  let ⟨d, ⟨⟨σ', h1, h2, h3, h4⟩, h5⟩, h6, h7⟩ := h
  ⟨d, σ', h1, h2, h3, h4, h5, h6, h7⟩

/-- A byte of `n` bytes from 8 above `b` is none of the 8 bytes from `b`. -/
theorem not_slot_of_add {b q : BitVec 64} {n : Nat} (hn : n + 8 ≤ 2 ^ 64) (h : InRange (b + 8#64) n q) :
    ¬ InRange b 8 q := by
  unfold InRange at *
  bv_omega

/-- A byte 8 or more above `b` is none of the 8 bytes from `b`. -/
theorem not_slot_add {b : BitVec 64} {o : Nat} (h1 : 8 ≤ o) (h2 : o < 2 ^ 64) : ¬ InRange b 8 (b + BitVec.ofNat 64 o) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2]
  omega

/-- A memory with `n` bytes of another. -/
theorem exists_patch (d e : DataMem) (b : BitVec 64) : ∀ {n : Nat}, n ≤ 2 ^ 64 →
    (∀ i < n, (e.get? (b + BitVec.ofNat 64 i)).isSome) →
    ∃ d1 : DataMem, (∀ p, InRange b n p → d1.get? p = e.get? p) ∧ ∀ p, ¬ InRange b n p → d1.get? p = d.get? p
  | 0, _, _ => ⟨d, fun _ h ↦ absurd h (Nat.not_lt_zero _), fun _ _ ↦ rfl⟩
  | n + 1, hn, hm => by
    obtain ⟨d1, h1, h2⟩ := exists_patch d e b (n := n) (by omega) fun i hi ↦ hm i (by omega)
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hm n (by omega))
    have hin : ∀ p, (InRange b (n + 1) p ↔ InRange b n p ∨ b + BitVec.ofNat 64 n = p) := fun p ↦ by
      have e1 : b + BitVec.ofNat 64 (p - b).toNat = p := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      unfold InRange
      constructor
      · intro h
        rcases Nat.lt_or_ge (p - b).toNat n with h' | h'
        · exact .inl h'
        · exact .inr (by rw [← e1, show (p - b).toNat = n by omega])
      · rintro (h | rfl)
        · omega
        · rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          omega
    have hg : ∀ p, (d1.insert (b + BitVec.ofNat 64 n) x).get? p =
        if b + BitVec.ofNat 64 n = p then some x else d1.get? p := fun p ↦ by
      rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, Std.ExtHashMap.get?_eq_getElem?]
      simp only [beq_iff_eq]
    refine ⟨d1.insert (b + BitVec.ofNat 64 n) x, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · rw [hg]
      by_cases h : b + BitVec.ofNat 64 n = p
      · rw [ite_eq_left h, ← h, hx]
      · rw [ite_eq_right h]
        exact h1 p (((hin p).mp hp).resolve_right h)
    · rw [hg, ite_eq_right fun h ↦ hp ((hin p).mpr (.inr h))]
      exact h2 p fun h ↦ hp ((hin p).mpr (.inl h))

/-- **The weaker contract's return as a call to which the slot is given**: the runtime's postcondition with the 8 bytes
as bytes that the call may write. The runtime does not take them. -/
theorem SlotAny.rtPost [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {tb : BitVec 64} {m m' : MachineData}
    (hpre : RtPre rt S σ m) (h : SlotAny m (TlsPost rt S σ tb m) m') :
    ∃ σ', RtPost rt S σ σ' (InRange (rspOf m) 8) m m' ∧ σ'.live = σ.live ∧
      reg m' .rax = tb + BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + 8#64) 8) ∧ HoleKept m m' ∧ m'.df = false ∧
      NoGift σ σ' m := by
  obtain ⟨d, ⟨⟨σ', ⟨hs, hinv, hla, hso, hown, hgs, hth⟩, hlive, hrax, hhole⟩, hdf⟩, hd, hk⟩ := h
  have hslot := fun p ↦ slot_ret (p := p) hpre.1
  have hng : NoGift σ σ' m := fun p hp ↦ (hown p hp).elim .inl fun h ↦ h.elim .inr False.elim
  have hat : RtAt rt σ' m'.dmem := RtAt.off (d := d) ⟨hinv, hla, hgs⟩ hd hk
    (fun p hp ho ↦ (hng p ho).elim (hpre.2.2.2.1 p (hslot p hp).1) fun hn ↦ by
      have := (hslot p hp).2
      rw [Option.isNone_iff_eq_none.mp hn] at this
      cases this)
    fun l hl i hi hp ↦ hpre.2.2.2.2.2 l hl i hi (hslot _ hp).1
  refine ⟨σ', ⟨⟨hs.1, fun p hp hm ↦ hk p (hs.2 p hp hm)⟩, hat.1, hat.2.1, fun p hp ↦ ?_, fun p hp ↦ ?_, hat.2.2, hth⟩,
    hlive, hrax, fun p hp hn ↦ ?_, hdf, hng⟩
  · refine (hd p fun h ↦ hp (.inr (.inr (.inl h)))).trans (hso p fun h ↦ hp ?_)
    exact h.imp_right fun h ↦ h.imp_right fun h ↦ h.elim False.elim .inr
  · exact (hng p hp).imp_right .inl
  · rw [hd p fun h ↦ ?_]
    · exact hhole p hp hn
    · have := (hslot p h).2
      rw [Option.isNone_iff_eq_none.mp hn] at this
      cases this

/-- **The weaker contract's return as the contract's from another memory at the call**: the call's own but for the slot,
which holds what the return leaves there. -/
theorem SlotAny.before [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {tb : BitVec 64} {m m' : MachineData}
    (hpre : RtPre rt S σ m) (h : SlotAny m (TlsPost rt S σ tb m) m') :
    ∃ d1 σ', SameOutside m.dmem d1 (InRange (rspOf m) 8) ∧ Kept m.dmem d1 ∧
      RtPost rt S σ σ' (fun _ ↦ False) { m with dmem := d1 } m' ∧ σ'.live = σ.live ∧ HoleKept { m with dmem := d1 } m' := by
  obtain ⟨σ', hpost, hlive, -, hhole, -, hng⟩ := h.rtPost hpre
  have hslot := fun p ↦ slot_ret (p := p) hpre.1
  obtain ⟨d, _, hd, -, -, -, -, -, hkd⟩ := h.split
  have hsm : ∀ p, InRange (rspOf m) 8 p → (m'.dmem.get? p).isSome := fun p hp ↦
    hkd p (hd.1.2 p (fun ho ↦ ho.elim (hpre.2.2.2.1 p (hslot p hp).1) id) (hslot p hp).2)
  · obtain ⟨d1, h1, h2⟩ := exists_patch m.dmem m'.dmem (rspOf m) (n := 8) (by decide) fun i hi ↦ hsm _ (by
      unfold InRange
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      omega)
    have hk : Kept m.dmem d1 := fun p hp ↦ by
      by_cases hs : InRange (rspOf m) 8 p
      · rw [h1 p hs]
        exact hsm p hs
      · rwa [h2 p hs]
    have hn : ∀ p, (d1.get? p).isNone → (m.dmem.get? p).isNone := fun p hp ↦ by
      cases hm : m.dmem.get? p with
      | none => rfl
      | some v =>
        have := hk p (by rw [hm]; rfl)
        rw [Option.isNone_iff_eq_none.mp hp] at this
        cases this
    have hn' : ∀ p, (m.dmem.get? p).isNone → (d1.get? p).isNone := fun p hp ↦ by
      rwa [h2 p fun hs ↦ by
        have := (hslot p hs).2
        rw [Option.isNone_iff_eq_none.mp hp] at this
        cases this]
    refine ⟨d1, σ', h2, hk, ⟨⟨hpost.1.1, fun p ho hm ↦ ?_⟩, hpost.2.1, hpost.2.2.1, fun p hp ↦ ?_, fun p hp ↦ ?_,
      hpost.2.2.2.2.2⟩, hlive, fun p hp hm ↦ hhole p hp (hn p hm)⟩
    · by_cases hs : InRange (rspOf m) 8 p
      · exact hsm p hs
      · exact hpost.1.2 p ho (by rwa [← h2 p hs])
    · by_cases hs : InRange (rspOf m) 8 p
      · exact (h1 p hs).symm
      · refine (hpost.2.2.2.1 p fun h ↦ hp ?_).trans (h2 p hs).symm
        rcases h with h | h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact absurd h hs
        · exact .inr (.inr (.inr (hn' p h)))
    · exact (hng p hp).imp_right fun h ↦ .inl (hn' p h)

end

end ProverAsm.Runtime.TlsPair

namespace NativeRustcX64.Sym.Cfg

open ProverAsm.Runtime.TlsPair

public section

variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H H' : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState} {S : SState} {rel : Option (BitVec 64 → Prop)}

/-- The return address's slot is a range of the region that RSP points into. -/
theorem slot_inLim (hA : At2 k m0 fsz Out H A P g st rel) {m : MachineData} (hm : Match (A.envAt k g st.data) S m)
    {r o j n : Nat} (hrsp : S.reg .rsp = some (.ptr r o)) (hr : A.rs[r]? = some (j, n)) (hn : o + 8 ≤ n) {a : BitVec 64}
    (ha : InRange (rspOf m) 8 a) : InLim (A.envAt k g st.data) [(r, o, o + 8)] a := by
  have hreg : (A.regions g)[r]? = some (g j, n) := by rw [Cut.regions_get, hr]; rfl
  have hnw := hA.wf.noWrap r (g j) n hreg
  have hb : rspOf m = g j + BitVec.ofNat 64 o := by
    rw [show rspOf m = _ from hm.regs .rsp _ hrsp]
    show (A.envAt k g st.data).base r + BitVec.ofInt 64 (o : Int) = _
    rw [Env.base_eq (env := A.envAt k g st.data) hreg, BitVec.ofInt_natCast]
  refine ⟨_, List.mem_singleton_self _, g j, n, hreg, ?_, ?_⟩ <;> dsimp only
  all_goals
    unfold InRange at ha
    rw [hb] at ha
    have h1 := toNat_add_ofNat (g j) o (by omega)
    have h2 := a.isLt
    rw [BitVec.toNat_sub, h1] at ha
    omega

/-- `callOk2`'s check of a word against the callee's ranges `clim`. -/
@[expose] def wordOff (σ : List (Nat × Sym)) (ex : List Nat) (A B : Cut) (clim : List (Nat × Nat × Nat)) (w : Write) : Bool :=
  match rmap σ ex A B w.r with
  | some r' => avoid A r' w.off (w.off + w.n) clim
  | none => true

omit [Host] in
/-- `callOk2` with other ranges of the callee: only `B`'s words depend on them. -/
theorem callOk2_clim {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {A B : Cut2}
    {p : Nat} {S : SState} {lim clim clim' cp : List (Nat × Nat × Nat)}
    (h : callOk2 σ res resM A B p S lim clim cp = true)
    (hw : B.words.all (wordOff σ (exOf res resM) A.toCut B.toCut clim') = true) :
    callOk2 σ res resM A B p S lim clim' cp = true := by
  unfold callOk2 at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := h
  refine ⟨⟨⟨⟨⟨⟨⟨⟨h1, ?_⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩
  rw [List.all_eq_true] at h5 hw ⊢
  intro w hm
  have a := h5 w hm
  have b := hw w hm
  unfold cwordOk2 at a ⊢
  unfold wordOff at b
  cases hr : rmap σ (exOf res resM) A.toCut B.toCut w.r with
  | none => simpa only [hr] using a
  | some r' =>
    simp only [hr, Bool.or_eq_true, Bool.and_eq_true] at a b ⊢
    exact a.imp_left fun h ↦ h.imp_left fun h ↦ ⟨h.1, b⟩

omit [Host] in
/-- The coverage of one more range. -/
theorem covered_snoc {l : List (Nat × Nat × Nat)} {f : Nat × Nat × Nat → Bool} {q : Nat × Nat × Nat} (h : l.all f = true)
    (hq : f q = true) : (l ++ [q]).all f = true := by
  rw [List.all_append, h, Bool.true_and]
  exact (Bool.and_true _).trans hq

/-- **A call leaf whose callee may leave any value in its return address's slot**: `At2.call` from the weaker contract.
`hB` is what `At2.call` asks, from the callee's own postcondition `Qc`. The slot is `B`'s stack below RSP: the cut's
words do not lie in it (`hok`), it is dirty (`hd`), and the aliases, the bounds and `P'` do not depend on it. -/
theorem At2.callSlot (hA : At2 k m0 fsz Out H A P g st rel) {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat} {Qc : MachineData → MachineData → Prop}
    {l : Label} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i)) {Pc : MachineData → Prop}
    (hspec : Spec (Kraken.Labels.label! l) Pc fun m => SlotAny m (Qc m)) (hPc : Pc st1.data)
    (hi : B.i = i) {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {p : Nat} {lim clim : List (Nat × Nat × Nat)}
    {Rc : BitVec 64 → Prop} {r o j n : Nat} (hrsp : S.reg .rsp = some (.ptr r o)) (hr : A.rs[r]? = some (j, n))
    (hn : o + 8 ≤ n)
    (hok : callOk2 σ res [] A B p S lim ((r, o, o + 8) :: clim) [] = true) (hp : B.rs.length ≤ p)
    (hd : ((A.dirty ++ lim).any fun q => q.1 == r && decide (q.2.1 ≤ o) && decide (o + 8 ≤ q.2.2)) = true)
    (hal : ∀ (g' : Nat → BitVec 64) (m : MachineData) (d : DataMem), SameOutside m.dmem d (InRange (rspOf st1.data) 8) →
      ∀ q ∈ B.aliases, q.1.eval (B.envAt k g' { m with dmem := d }) = q.1.eval (B.envAt k g' m))
    (hbd : ∀ (g' : Nat → BitVec 64) (m : MachineData) (d : DataMem), SameOutside m.dmem d (InRange (rspOf st1.data) 8) →
      ∀ q ∈ B.bounds, q.1.eval (B.envAt k g' { m with dmem := d }) = q.1.eval (B.envAt k g' m))
    (hP : ∀ (g' : Nat → BitVec 64) (m : MachineData) (d : DataMem), SameOutside m.dmem d (InRange (rspOf st1.data) 8) →
      Kept m.dmem d → Qc st1.data m → P' g' m → P' g' { m with dmem := d })
    (hB : ∀ st2 : MachineState, Qc st1.data st2.data →
      CallEff (A.envAt k g st.data) Out m0 B (gC σ res [] (A.envAt k g st.data) st2.data) p clim
        Rc st1.data st2.data rel ∧
      (∀ c ∈ ([] : List (Nat × Nat × Nat)), ∀ j < c.2.2, st2.data.dmem.get?
        ((B.envAt k (gC σ res [] (A.envAt k g st.data) st2.data) st2.data).base c.1 +
          BitVec.ofNat 64 j) =
        st1.data.dmem.get? ((A.envAt k g st.data).base c.2.1 + BitVec.ofNat 64 j)) ∧
      Fresh2 m0 st2.data Out B (gC σ res [] (A.envAt k g st.data) st2.data) p ∧
      (∀ q ∈ B.aliases,
        q.1.eval (B.envAt k (gC σ res [] (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gC σ res [] (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds,
        (q.1.eval (B.envAt k (gC σ res [] (A.envAt k g st.data) st2.data) st2.data)).toNat <
          q.2) ∧
      (∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim ++ clim) a ∨ H g a →
        InLim (B.envAt k (gC σ res [] (A.envAt k g st.data) st2.data) st2.data) B.dirty a ∨
          H' (gC σ res [] (A.envAt k g st.data) st2.data) a ∨ Out a ∨ Unm m0 a) ∧
      P' (gC σ res [] (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 fsz Out H' B P' (gC σ res [] (A.envAt k g st.data) st2.data) st2 rel) st1 := by
  refine call_leaf hpc hspec hPc fun st2 hpc2 hsp2 hq => .done _ ?_
  refine At2.call_result (cp := []) (Rc := Rc) (Qc := fun _ m => SlotAny st1.data (Qc st1.data) m) hA hm hi hok hpc2 hsp2 hq
    fun st3 hq => ?_
  obtain ⟨d, hQ, hs, hk⟩ := hq
  obtain ⟨he, -, -, ha, hb, hc, h⟩ := hB ⟨{ st3.data with dmem := d }, st3.pc⟩ hQ
  have hslot : ∀ a, InRange (rspOf st1.data) 8 a → InLim (A.envAt k g st.data) [(r, o, o + 8)] a := fun a =>
    slot_inLim hA hm hrsp hr hn
  have hcons : ∀ a, InLim (A.envAt k g st.data) ((r, o, o + 8) :: clim) a ↔
      InLim (A.envAt k g st.data) [(r, o, o + 8)] a ∨ InLim (A.envAt k g st.data) clim a := fun a =>
    inLim_append (l1 := [(r, o, o + 8)])
  refine ⟨⟨fun a hn => ?_, he.rc, he.apart, ?_, he.saved⟩, fun c hc => absurd hc List.not_mem_nil, fresh2_none hp,
    fun q hq => ?_, fun q hq => ?_, fun a hh => hc a ?_, hP _ { st3.data with dmem := d } _ hs hk hQ h⟩
  · refine (hs a fun h => hn (.inl ((hcons a).mpr (.inl (hslot a h))))).trans (he.frame a fun h => hn ?_)
    exact h.imp_left fun h => (hcons a).mpr (.inr h)
  · have hk1 := he.kept
    cases rel with
    | none => exact fun a ha => hk a (hk1 a ha)
    | some R => exact fun a hn ha => hk a (hk1 a hn ha)
  · exact (hal _ { st3.data with dmem := d } _ hs q hq).trans (ha q hq)
  · exact Nat.lt_of_le_of_lt (Nat.le_of_eq (congrArg BitVec.toNat (hbd _ { st3.data with dmem := d } _ hs q hq))) (hb q hq)
  · refine hh.imp_left fun h => ?_
    rw [inLim_append, hcons] at h
    rw [inLim_append]
    rcases h with h | h | h
    · exact .inl h
    · refine .inl ?_
      obtain ⟨q, hq, hq'⟩ := List.any_eq_true.mp hd
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
      obtain ⟨q0, hq0, b, sz, hb, h1, h2⟩ := h
      obtain rfl := List.mem_singleton.mp hq0
      obtain ⟨⟨h3, h4⟩, h5⟩ := hq'
      dsimp only at hb h1 h2
      exact ⟨q, hq, b, sz, by rw [h3]; exact hb, by omega, by omega⟩
    · exact .inr h

end

end NativeRustcX64.Sym.Cfg
