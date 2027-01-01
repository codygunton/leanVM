module

public import ProverX64V3Clmul.Whir.Open.HeapWalk.Calls
import ProverX64V3Clmul.KeccakGkr.RowsSums.SlotKit
import all ProverX64V3Clmul.Whir.Open.HeapWalk.Calls

/-!
# The walk of a function that allocates: `posix_memalign`

`HAt.memalign`: a walk's leaf at the call, with the word for the answer in the frame, and the next cut at its return. EAX tells of a failure.
-/

namespace ProverX64V3Clmul.Whir.Open.HeapWalk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

/-- **`posix_memalign`'s answer** `v` in RAX, `p` the word that it writes: a failure and nothing new, or a new block of `n` bytes aligned to `a`. -/
@[expose] public def GotA (new new' : List (BitVec 64 × Nat)) (v p : BitVec 64) (n a : Nat) : Prop :=
  (v.setWidth 32 ≠ 0 ∧ new' = new) ∨ (v.setWidth 32 = 0 ∧ p ≠ 0 ∧ p.toNat % a = 0 ∧ new' = (p, n) :: new)

public section

section
variable [Kraken.Labels] {rt : Runtime} {σb : RtState} {mb : MachineData} {St : BitVec 64 → Prop} {old new : List (BitVec 64 × Nat)} {txt : List (BitVec 64 × List UInt8)}
  {σ σ' : RtState} {d d' : MachineData} {S n : Nat} {p : BitVec 64} {G : BitVec 64 → Prop}

/-- **A new block of a call that also writes `G`**, bytes of the run, and gives the runtime nothing. -/
theorem _root_.ProverAsm.Runtime.Heap.handed (h : Heap rt σb mb St old new txt σ d) (hpost : RtPost rt S σ σ' G d d') (hng : NoGift σ σ' d) (hn : 0 < n)
    (hh : Handed S σ σ' (fun _ ↦ False) d d' p n) (hl : σ'.live = (p, n) :: σ.live) (hscr : ∀ q, scratch d S q → St q) (hG : ∀ q, G q → St q) :
    Heap rt σb mb St old ((p, n) :: new) [] σ' d' := by
  have hbyte : ∀ q, InRange p n q → HeapBase σb mb old q := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := exists_off (b := (p, n)) hq
    rcases (hh.2.2 i hi).1 with h' | h' | h'
    · exact h.own _ h'
    · exact h.none h'
    · exact h'.elim
  refine h.call hpost (fun _ hb ↦ hb) hscr (fun q hq ↦ .inr (hG q hq)) (fun _ hq ↦ hq.elim) (fun q _ ho ↦ (hng q ho).elim (h.own q) h.none) (fun b ↦ ?_) (fun b hb ↦ ?_) (fun b hb ↦ ?_)
    fun _ h ↦ (nomatch h)
  · rw [hl, List.mem_cons, List.mem_cons, h.live b]
    tauto
  · rcases List.mem_cons.mp hb with rfl | hb
    · exact hbyte
    · exact h.base b hb
  · rcases List.mem_cons.mp hb with rfl | hb
    · intro hc
      have hlv := (h.live (p, n)).mpr (.inl hc)
      rcases (hh.2.2 0 hn).1 with h' | h' | h'
      · exact h.rtAt.2.1.1 _ hlv 0 hn h'
      · exact not_none_of_some ((h.rtAt.2.1.2.2 _ hlv).1 0 hn) h'
      · exact h'
    · exact h.fresh b hb

end

section
variable [Host] {x : Fx} {k : Nat} {A B : Cut2} {new : List (BitVec 64 × Nat)} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}

/-- **A call of `posix_memalign`** for `n` bytes aligned to `2 ^ e`, its answer at `o` in the frame. -/
theorem HAt.memalign (h : HAt x k A new P g st) (hx : Ok x) {S : SState} (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "posix_memalign" i)) {Stp : MachineState → Prop} {S0 : Nat} (hlib : PosixMemalignSpec x.rt S0) (hS : S0 + x.F ≤ x.S)
    (hs : S.reg .rsp = some (.ptr 0 0)) {o e n : Nat} (hrdi : S.reg .rdi = some (.ptr 0 (o : Int))) (ho : 8 ≤ o ∧ o + 8 ≤ x.F) (he : 3 ≤ e ∧ (reg st1.data .rsi).toNat = 2 ^ e)
    (hn : (reg st1.data .rdx).toNat = n) (h0 : 0 < n) (hi : B.i = i) {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)}
    {lim resM : List (Nat × Nat × Nat)} (hok : callC x.F σ res A B S lim [(0, o, o + 8)] resM = true) {P' : List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop}
    (hB : ∀ (d2 : MachineData) new', GotA new new' (reg d2 .rax) (word d2.dmem (g 17 + BitVec.ofNat 64 o)) n (2 ^ e) → Hp x new' d2 →
      Same x new st.data.dmem d2.dmem (InLim (A.envAt k g st.data) lim) →
      Regs x B new' (gC σ res resM (A.envAt k g st.data) d2) ∧ AliasOk k B (gC σ res resM (A.envAt k g st.data) d2) d2 ∧ P' new' (gC σ res resM (A.envAt k g st.data) d2) d2) :
    Eventually (step1 Host.exe) (fun st2 ↦ (∃ new', HAt x k B new' (P' new') (gC σ res resM (A.envAt k g st.data) st2.data) st2) ∨ Stp st2) st1 := by
  have hok' := hok
  simp only [callC, Bool.and_eq_true] at hok'
  obtain ⟨hp1, hl⟩ := h.leaf hx hm (by have := hok'.1.1.1; simp only [callOk2, Bool.and_eq_true] at this; exact this.1.1.1.1.2)
    (by simpa only [List.all_eq_true, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, Nat.ble_eq] using hok'.1.2)
  obtain ⟨⟨σr, hh⟩, hdf⟩ := id hp1
  have hr := h.rsp hm hs
  obtain ⟨c1, c2⟩ := hx.callee hr hS hh hdf
  have hrd : reg st1.data .rdi = g 17 + BitVec.ofNat 64 o := by
    refine (hm.regs .rdi _ hrdi).trans ?_
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 (o : Int) = _
    rw [Env.base_eq (show (A.envAt k g st.data).regions[0]? = some (g 17, x.F + 8) from by show (A.regions g)[0]? = _; rw [Cut.regions_get, h.regs.fr]; rfl), BitVec.ofInt_natCast]
  have hb := hx.fb h.at2.fixed
  have hrsp := hx.rsp
  have hroom := hx.room
  have h17 : rspOf st1.data = g 17 := hr.trans (base_eq h.at2.fixed).symm
  -- the answer's bytes
  have out : ∀ i < 8, x.Fr (g 17 + BitVec.ofNat 64 (o + i)) ∧ (g 17 + BitVec.ofNat 64 (o + i)).toNat = (g 17).toNat + (o + i) := fun i hi ↦ hx.frameB h.at2.fixed (by omega)
  have outNo : ∀ i < 8, ¬ σr.own (g 17 + BitVec.ofNat 64 (o + i)) := fun i hi ho ↦ (hx.st _ (.inl (hx.fr (out i hi).1))).1 (hh.own _ ho)
  have outIn : ∀ q, InRange (g 17 + BitVec.ofNat 64 o) 8 q → ∃ i < 8, q = g 17 + BitVec.ofNat 64 (o + i) := fun q hq ↦ by
    obtain ⟨i, hi, e⟩ := exists_off (b := (g 17 + BitVec.ofNat 64 o, 8)) hq
    exact ⟨i, hi, e.trans (shift_add _ _ _)⟩
  have hnw : NoWrap (g 17 + BitVec.ofNat 64 o) 8 := by
    have := (out 0 (by decide)).2
    unfold NoWrap
    rw [Nat.add_zero] at this
    rw [this]
    omega
  have h0in : (A.envAt k g st.data).regions[0]? = some (g 17, x.F + 8) := by show (A.regions g)[0]? = _; rw [Cut.regions_get, h.regs.fr]; rfl
  refine h.call hx hm hpc (Qc := fun m m' ↦ PosixMemalignPost x.rt S0 σr m m' ∧ m'.df = false) (fun m hm ↦ (hlib σr m hm).mono fun _ h ↦ .inl h)
    ⟨⟨c1, ⟨e, he.1, he.2⟩, ?_, by rw [hrd]; exact hnw, ?_, ?_, by omega⟩, c2⟩ hi hok (kp := new) (fun _ h ↦ h) h.regs (W := InRange (g 17 + BitVec.ofNat 64 o) 8) (fun q hq ↦ ?_) fun d2 hq ↦ ?_
  · rw [hrd]
    intro i hi
    rw [shift_add]
    exact (hp1.mapped (hx.st _ (.inl (hx.fr (out i hi).1))).1).2
  · rw [hrd]
    intro i hi
    rw [shift_add]
    refine ⟨outNo i hi, fun hsr ↦ ?_⟩
    have e2 := (out i hi).2
    unfold scratchRet at hsr
    rw [h17] at hsr
    have e3 : (g 17 - BitVec.ofNat 64 S0).toNat = (g 17).toNat - S0 := ChunkWalk.toNat_sub (by omega)
    rw [inRange_iff (by rw [e3]; omega), e3] at hsr
    omega
  · rw [hrd]
    intro l hl i hi hq
    obtain ⟨j, hj, e⟩ := outIn _ hq
    exact (hx.st _ (.inl (hx.fr (out j hj).1))).2 l hl i hi e.symm
  · obtain ⟨i, hi, rfl⟩ := outIn q hq
    have e2 := (out i hi).2
    exact .inl ⟨(0, o, o + 8), List.mem_singleton_self _, g 17, x.F + 8, h0in, by simp only; omega, by simp only; omega⟩
  · obtain ⟨⟨σ', ha, hhole⟩, hdf'⟩ := hq
    have hdf' := And.intro hdf' hhole
    have hscr : ∀ q, scratch st1.data S0 q → x.St q := fun q hq ↦ .inl (LibcWitness.scratch_scratchRet ((hx.low hr hS).1 hq).1)
    have key : ∃ new', GotA new new' (reg d2 .rax) (word d2.dmem (g 17 + BitVec.ofNat 64 o)) n (2 ^ e) ∧
        Eff x new new' st1.data d2 (InRange (g 17 + BitVec.ofNat 64 o) 8) := by
      rcases ha with ⟨e0, q, hpost, hng, hw, hhd, hal, hlv⟩ | ⟨e0, hpost, hlv⟩
      · rw [hn] at hhd hlv
        rw [he.2] at hal
        rw [hrd] at hw hpost
        have hh' := hh.handed hpost hng h0 hhd hlv hscr fun q hq ↦ by
          obtain ⟨i, hi, rfl⟩ := outIn q hq
          exact .inl (hx.fr (out i hi).1)
        have hq0 : q ≠ 0 := (hpost.2.2.1.2.2 (q, n) (by rw [hlv]; exact List.mem_cons_self)).2.2.1
        have ew : word d2.dmem (g 17 + BitVec.ofNat 64 o) = q := by
          refine KeccakGkr.RowsSums.byteOf_inj fun u hu ↦ ?_
          have h1 := get?_of_word hw.1 hu
          rw [hw.byte hu, ← LibcWitness.byteOf_eq] at h1
          exact (Option.some.inj h1).symm
        exact ⟨(q, n) :: new, .inr ⟨e0, by rw [ew]; exact hq0, by rw [ew]; exact hal, by rw [ew]⟩, Eff.rt hx hr hS hh hdf hpost hh' hdf' (fun _ h ↦ h) fun _ h ↦ List.mem_cons_of_mem _ h⟩
      · have hh' : Heap x.rt x.σ0 x.m0 x.St x.gv new [] σ' d2 :=
          hh.call hpost (fun _ h ↦ h) hscr (fun _ h ↦ h.elim) (fun _ h ↦ h.elim) (fun _ h ↦ h.elim) (fun b ↦ by rw [hlv]; exact hh.live b) hh.base hh.fresh fun _ h ↦ by cases h
        have hE : Eff x new new st1.data d2 fun _ ↦ False := Eff.rt hx hr hS hh hdf hpost hh' hdf' (fun _ h ↦ h) fun _ h ↦ h
        exact ⟨new, .inl ⟨e0, rfl⟩, ⟨hE.saved, hE.hp, hE.keep, fun q hq _ ↦ hE.same q hq id⟩⟩
    obtain ⟨new', hg, hE⟩ := key
    refine ⟨new', hE, ?_⟩
    have same : Same x new st.data.dmem d2.dmem (InLim (A.envAt k g st.data) lim) := fun q hq hn ↦ by
      refine (hE.same q (.inr hq) fun hw ↦ ?_).trans (hl q hq hn)
      obtain ⟨i, hi, rfl⟩ := outIn q hw
      exact hx.live_off hp1 hq (hx.fr (out i hi).1)
    obtain ⟨b1, b2, b3⟩ := hB d2 new' hg hE.hp same
    exact ⟨b1, b2, fun _ ↦ b3⟩

end

end

#guard_axioms HAt.memalign

end ProverX64V3Clmul.Whir.Open.HeapWalk
