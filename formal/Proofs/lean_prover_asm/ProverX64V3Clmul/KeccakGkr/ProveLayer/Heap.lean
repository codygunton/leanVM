module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Base
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `prove_layer`'s heap between cuts (x86-64)

`Hp c r X Ls dr m0 σ m`: `LSt` for the caller's bytes `X` and the live blocks `Ls`, whose bytes hold what
they held in `m0`.

- `Hp.free`: a call of `free` on a block of `Ls`, which leaves the list.
- `LSt.calloc`: a call of `calloc`, whose block is off the caller's bytes and the stack.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.KeccakGkr.Skip

public section

/-- The caller's bytes and the blocks' of `Ls`. -/
@[expose] def XL (X : BitVec 64 → Prop) (Ls : List (BitVec 64 × Nat)) (q : BitVec 64) : Prop :=
  X q ∨ ∃ b ∈ Ls, InRange b.1 b.2 q

/-- **The state between cuts with the blocks `Ls`** (see the module's docstring). -/
structure Hp [Host] (c : DispCtx) (r : Nat) (X : BitVec 64 → Prop) (Ls : List (BitVec 64 × Nat))
    (dr : List (Nat × Nat)) (m0 : MachineData) (σ : RtState) (m : MachineData) : Prop where
  ls : LSt c r (XL X Ls) dr m0 σ m
  live : ∀ b ∈ Ls, b ∈ σ.live
  offX : ∀ b ∈ Ls, ∀ q, InRange b.1 b.2 q → ¬ X q

section
variable [Host] {c : DispCtx} {r : Nat} {X X' : BitVec 64 → Prop} {dr : List (Nat × Nat)}
  {m0 m m' : MachineData} {σ σ' : RtState}

/-- Fewer bytes of the caller's. -/
theorem LSt.sub (h : LSt c r X dr m0 σ m) (hX : ∀ q, X' q → X q) : LSt c r X' dr m0 σ m :=
  ⟨h.fr, fun q hq ↦ h.off q (hX q hq), h.rsp, h.df, h.rbp, h.stk, h.rt, fun q hq ↦ h.keep q (hX q hq), h.low, h.frame, h.hole⟩

/-- Two different live blocks have no byte in common. -/
theorem LSt.live_apart (h : LSt c r X dr m0 σ m) {a b : BitVec 64 × Nat} (ha : a ∈ σ.live) (hb : b ∈ σ.live)
    (hne : a ≠ b) {q : BitVec 64} (h1 : InRange a.1 a.2 q) : ¬ InRange b.1 b.2 q := fun h2 ↦ by
  have hN1 := (h.live ha).2.1
  have hN2 := (h.live hb).2.1
  have : a.1.toNat + a.2 ≤ b.1.toNat ∨ b.1.toNat + b.2 ≤ a.1.toNat := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
    have hp := List.pairwise_iff_getElem.mp h.rt.2.1.2.1
    rcases Nat.lt_trichotomy i j with hij | rfl | hij
    · exact hp i j hi hj hij
    · exact absurd rfl hne
    · exact (hp j i hj hi hij).symm
  unfold NoWrap at hN1 hN2
  rw [ProverX64V3Clmul.Runtime.inRange_iff hN1] at h1
  rw [ProverX64V3Clmul.Runtime.inRange_iff hN2] at h2
  omega

/-- A byte of a live block is data memory and none the runtime's. -/
theorem LSt.live_byte (h : LSt c r X dr m0 σ m) {b : BitVec 64 × Nat} (hb : b ∈ σ.live) {q : BitVec 64}
    (hq : InRange b.1 b.2 q) : (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧ GotApart q 1 := by
  have hl := h.live hb
  have hg := h.rt.2.2.2.1 b hb
  obtain ⟨j, hj, rfl⟩ := Skip.eq_add_of_inRange hq
  refine ⟨hl.1 j hj, hl.2.2.2 j hj, fun l hl' i' hi' hin ↦ ?_⟩
  obtain ⟨i'', hi'', he⟩ := Skip.eq_add_of_inRange hin
  obtain rfl : i'' = 0 := by omega
  exact hg l hl' i' hi' (by rw [he, BitVec.add_zero]; exact hq)

/-- Across a stretch that leaves memory as it was. -/
theorem LSt.same (h : LSt c r X dr m0 σ m) {r' : Nat} (hr : rspOf m' = c.base + BitVec.ofNat 64 r')
    (hdf : m'.df = false) (hbp : reg m' .rbp = reg m .rbp) (hd : m'.dmem = m.dmem) : LSt c r' X dr m0 σ m' :=
  h.writes (fun _ h ↦ h) hr hdf hbp (fun _ h ↦ by rw [hd]; exact h) (fun _ _ ↦ by rw [hd]) fun _ _ _ ↦ by rw [hd]

/-- The same blocks in another order. -/
theorem Hp.congr {Ls Ls' : List (BitVec 64 × Nat)} (h : Hp c r X Ls dr m0 σ m) (hm : ∀ x, x ∈ Ls' → x ∈ Ls) :
    Hp c r X Ls' dr m0 σ m :=
  ⟨h.ls.sub fun _ hq ↦ hq.imp_right fun ⟨x, hx, h⟩ ↦ ⟨x, hm x hx, h⟩, fun x hx ↦ h.live x (hm x hx),
    fun x hx ↦ h.offX x (hm x hx)⟩

/-- The state with another `LSt` for the same bytes. -/
theorem Hp.to {Ls : List (BitVec 64 × Nat)} {r' : Nat} {dr' : List (Nat × Nat)} (h : Hp c r X Ls dr m0 σ m)
    (L : LSt c r' (XL X Ls) dr' m0 σ m') : Hp c r' X Ls dr' m0 σ m' := ⟨L, h.live, h.offX⟩

/-- A word of a block of `Ls` is the start's. -/
theorem Hp.word {Ls : List (BitVec 64 × Nat)} (h : Hp c r X Ls dr m0 σ m) {b : BitVec 64 × Nat} (hb : b ∈ Ls)
    {o n v : Nat} (ho : o + n ≤ b.2) (hw : WordAt m0.dmem (b.1 + BitVec.ofNat 64 o) n v) :
    WordAt m.dmem (b.1 + BitVec.ofNat 64 o) n v :=
  h.ls.wordX (fun i hi ↦ .inr ⟨b, hb, by rw [add_add_ofNat]; exact inRange_of_lt _ (by omega)⟩) hw

/-- Part of a block of `Ls` is a region of a walk. -/
theorem Hp.region {Ls : List (BitVec 64 × Nat)} (h : Hp c r X Ls dr m0 σ m) {b : BitVec 64 × Nat} (hb : b ∈ Ls)
    {o n : Nat} (hn : 0 < n) (ho : o + n ≤ b.2) : Reg1 c m (b.1 + BitVec.ofNat 64 o, n) := by
  have hN := (h.ls.live (h.live b hb)).2.1
  have h2 := (h.ls.rt.2.1.2.2 b (h.live b hb)).2.2.2.1
  unfold NoWrap at hN
  refine h.ls.regX hn ?_ fun q hq ↦ .inr ⟨b, hb, ?_⟩
  · unfold NoWrap
    have : (b.1 + BitVec.ofNat 64 o).toNat = (b.1.toNat + o) % 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod]
    rw [this, Nat.mod_eq_of_lt (by omega)]
    omega
  · obtain ⟨i, hi, rfl⟩ := Skip.eq_add_of_inRange hq
    rw [add_add_ofNat]
    exact inRange_of_lt _ (by omega)

end

section
variable [Host] {c : DispCtx} {X : BitVec 64 → Prop} {dr : List (Nat × Nat)}
  {m0 : MachineData} {σ : RtState} {Si : Nat}

/-- **A call of `free`** on a block of `Ls`: the blocks `Ls'` other than it stay, and so does the content of
every other live block off the stack. -/
theorem Hp.free {Ls Ls' : List (BitVec 64 × Nat)} {st : MachineState} (h : Hp c 8 X Ls dr m0 σ st.data)
    (hSi : Si + 8 ≤ c.S) (hfree : FreeSpec c.rt Si) (hpc : st.pc = Kraken.label! "free") {b : BitVec 64 × Nat}
    (hdi : reg st.data .rdi = b.1) (hb : b ∈ Ls) (hsub : ∀ x ∈ Ls', x ∈ Ls ∧ x ≠ b) {R : MachineState → Prop}
    (cont : ∀ st' σ', st'.pc = retOf st.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) →
      Hp c 16 X Ls' dr m0 σ' st'.data → σ'.live = σ.live.erase b → SameThreads σ σ' →
      (∀ x ∈ σ.live, x ≠ b → (∀ q, InRange x.1 x.2 q → ¬ skipK.Stk c q) →
        x ∈ σ'.live ∧ ∀ q, InRange x.1 x.2 q → st'.data.dmem.get? q = st.data.dmem.get? q) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hbl := h.live b hb
  have hbS : ∀ q, InRange b.1 b.2 q → ¬ skipK.Stk c q := fun q hq ↦ h.ls.off q (.inr ⟨b, hb, hq⟩)
  refine free_call_off hfree hpc (h.ls.rtPre hSi) (.of (by rw [h.ls.rsp, BitVec.toNat_add]; have := h.ls.fr.al; simp only [BitVec.toNat_ofNat]; omega) h.ls.df) (n := b.2) (by rw [hdi]; exact hbl)
    (fun i hi hs ↦ hbS _ (by rw [hdi]; exact inRange_of_lt _ hi) (scratchRet_stk h.ls.fr h.ls.rsp hSi hs))
    fun st' σ' h1 h2 h3 h4 hF hl hhk ↦ ?_
  rw [hdi] at hF hl
  have hap : ∀ x ∈ σ.live, x ≠ b → ∀ q, InRange x.1 x.2 q → ¬ InRange b.1 b.2 q := fun x hx hne q hq ↦
    h.ls.live_apart hx hbl hne hq
  have hoff' : ∀ q, XL X Ls' q → ¬ InRange b.1 b.2 q := by
    rintro q (hq | ⟨x, hx, hq⟩) hin
    · exact h.offX b hb q hin hq
    · exact hap x (h.live x (hsub x hx).1) (hsub x hx).2 q hq hin
  have L := (h.ls.sub (X' := XL X Ls') fun q hq ↦ hq.imp_right fun ⟨x, hx, h⟩ ↦ ⟨x, (hsub x hx).1, h⟩).call
    hSi (D := fun _ ↦ False) (Skip.Frame.of_base hF hhk) h2 h4 (h3 .rbp rfl) (fun q hq ↦ .inl hq) (fun _ h ↦ h.elim)
    fun q hq ↦ ⟨fun h' ↦ hoff' q h' hq, hbS q hq⟩
  have hmem : ∀ x ∈ σ.live, x ≠ b → x ∈ σ'.live := fun x hx hne ↦ by
    rw [hl]; exact (List.mem_erase_of_ne hne).mpr hx
  refine cont st' σ' h1 h3 ⟨L, fun x hx ↦ hmem x (h.live x (hsub x hx).1) (hsub x hx).2,
    fun x hx ↦ h.offX x (hsub x hx).1⟩ hl hF.2.2.2.2.2.2 fun x hx hne hxS ↦ ⟨hmem x hx hne, fun q hq ↦ ?_⟩
  obtain ⟨h5, h6, -⟩ := h.ls.live_byte hx hq
  refine hF.2.2.2.1 q fun h' ↦ ?_
  rcases h' with h' | h' | h' | h'
  · exact h6 h'
  · exact hxS q hq (scratchRet_stk h.ls.fr h.ls.rsp hSi (scratchRet_of_scratch h'))
  · exact hap x hx hne q hq h'
  · exact not_isNone_of_isSome h5 h'

/-- **A call of `calloc`** of `n` bytes: null, or a block of zeros off the caller's bytes and the stack. -/
theorem LSt.calloc {st : MachineState} (h : LSt c 8 X dr m0 σ st.data)
    (hSi : Si + 8 ≤ c.S) (hca : CallocSpec c.rt Si) (hpc : st.pc = Kraken.label! "calloc") {n : Nat}
    (hdi : (reg st.data .rdi).toNat * (reg st.data .rsi).toNat = n) (hn : 0 < n) {R : MachineState → Prop}
    (cont : ∀ st' σ', st'.pc = retOf st.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) →
      LSt c 16 X dr m0 σ' st'.data → SameThreads σ σ' →
      ((reg st'.data .rax = 0 ∧ Host.refuses) ∨ (reg st'.data .rax ≠ 0 ∧ σ'.live = (reg st'.data .rax, n) :: σ.live ∧
        BytesAt st'.data.dmem (reg st'.data .rax) (List.replicate n 0) ∧
        ∀ q, InRange (reg st'.data .rax) n q → ¬ X q ∧ ¬ skipK.Stk c q ∧ ∀ x ∈ σ.live, ¬ InRange x.1 x.2 q)) →
      (∀ x ∈ σ.live, (∀ q, InRange x.1 x.2 q → ¬ skipK.Stk c q) →
        ∀ q, InRange x.1 x.2 q → st'.data.dmem.get? q = st.data.dmem.get? q) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  refine calloc_call hca hpc (h.rtPre hSi) (by rw [hdi]; exact hn) (.of (by rw [h.rsp, BitVec.toNat_add]; have := h.fr.al; simp only [BitVec.toNat_ofNat]; omega) h.df) fun st' σ' h1 h2 h3 h4 hF hres ↦ ?_
  have L := h.call hSi (D := fun _ ↦ False) hF h2 h4 (h3.1 .rbp rfl) (fun q hq ↦ .inl hq) (fun _ h ↦ h.elim) fun _ h ↦ h.elim
  refine cont st' σ' h1 (fun r hr ↦ h3.1 r hr) L hF.2.2.2.2.2.2.1 ?_ fun x hx hxS q hq ↦ ?_
  · rcases hres with ⟨h0, -, why⟩ | ⟨hne, hH, hz, hl⟩
    · exact .inl ⟨h0, why⟩
    · rw [hdi] at hH hz hl
      refine .inr ⟨hne, hl, hz, fun q hq ↦ ?_⟩
      obtain ⟨i, hi, rfl⟩ := Skip.eq_add_of_inRange hq
      rcases (hH.2.2 i hi).1 with h' | h' | h'
      · exact ⟨fun hX ↦ (h.keep _ hX).2.2 h', fun hs ↦ (h.stk _ hs).2.1 h', fun x hx hin ↦
          (h.live_byte hx hin).2.1 h'⟩
      · exact ⟨fun hX ↦ not_isNone_of_isSome (h.keep _ hX).2.1 h', fun hs ↦ not_isNone_of_isSome (h.stk _ hs).1 h',
          fun x hx hin ↦ not_isNone_of_isSome (h.live_byte hx hin).1 h'⟩
      · exact h'.elim
  · obtain ⟨h5, h6, -⟩ := h.live_byte hx hq
    refine hF.2.2.2.1 q fun h' ↦ ?_
    rcases h' with h' | h' | h' | h'
    · exact h6 h'
    · exact hxS q hq (scratchRet_stk h.fr h.rsp hSi (scratchRet_of_scratch h'))
    · exact h'
    · exact not_isNone_of_isSome h5 h'

/-! ## Steps that free blocks -/

/-- **From `m` to `m'`, some blocks of `Ls` freed**: the state at `m'` relative to `m` with the blocks `Ls'`
left; the live blocks not in `Ls` still live, those off the stack with their content. -/
structure Adv (c : DispCtx) (X : BitVec 64 → Prop) (Ls Ls' : List (BitVec 64 × Nat)) (dr : List (Nat × Nat))
    (σ : RtState) (m : MachineData) (σ' : RtState) (m' : MachineData) : Prop where
  hp : Hp c 16 X Ls' dr m σ' m'
  sub : ∀ x ∈ Ls', x ∈ Ls
  th : SameThreads σ σ'
  live : ∀ x ∈ σ.live, x ∉ Ls → x ∈ σ'.live
  back : ∀ x ∈ σ'.live, x ∈ σ.live
  cont : ∀ x ∈ σ.live, x ∉ Ls → (∀ q, InRange x.1 x.2 q → ¬ skipK.Stk c q) →
    ∀ q, InRange x.1 x.2 q → m'.dmem.get? q = m.dmem.get? q

theorem Hp.rebase {r : Nat} {Ls : List (BitVec 64 × Nat)} {m : MachineData} (h : Hp c r X Ls dr m0 σ m) :
    Hp c r X Ls [(0, 16)] m σ m := ⟨h.ls.rebase, h.live, h.offX⟩

/-- More ranges. -/
theorem LSt.mono_dr {r : Nat} {dr' : List (Nat × Nat)} {m : MachineData} (h : LSt c r X dr m0 σ m)
    (hs : ∀ ab ∈ dr, ab ∈ dr') : LSt c r X dr' m0 σ m :=
  ⟨h.fr, h.off, h.rsp, h.df, h.rbp, h.stk, h.rt, h.keep, hs _ h.low, fun j hj ho ↦ h.frame j hj fun ab hab ↦ ho ab (hs ab hab),
    h.hole⟩

/-- Two stretches in turn, the blocks fewer. -/
theorem Hp.trans {r r' : Nat} {Ls Ls' : List (BitVec 64 × Nat)} {dr' dr'' : List (Nat × Nat)} {m m' : MachineData}
    {σ' : RtState} (h : Hp c r X Ls dr m0 σ m) (h' : Hp c r' X Ls' dr' m σ' m') (hs : ∀ x ∈ Ls', x ∈ Ls)
    (h1 : ∀ ab ∈ dr, ab ∈ dr'') (h2 : ∀ ab ∈ dr', ab ∈ dr'') : Hp c r' X Ls' dr'' m0 σ' m' :=
  ⟨((h.congr hs).ls.trans h'.ls).mono_dr fun ab hab ↦ (List.mem_append.mp hab).elim (h1 ab) (h2 ab), h'.live, h'.offX⟩

theorem Adv.trans {Ls Ls' Ls'' : List (BitVec 64 × Nat)} {m m' m'' : MachineData} {σ' σ'' : RtState}
    (h : Adv c X Ls Ls' dr σ m σ' m') (h' : Adv c X Ls' Ls'' dr σ' m' σ'' m'') : Adv c X Ls Ls'' dr σ m σ'' m'' :=
  ⟨h.hp.trans h'.hp h'.sub (fun _ h ↦ h) (fun _ h ↦ h), fun x hx ↦ h.sub x (h'.sub x hx),
    ⟨h'.th.1.trans h.th.1, h'.th.2.trans h.th.2⟩,
    fun x hx hn ↦ h'.live x (h.live x hx hn) fun h'' ↦ hn (h.sub x h''), fun x hx ↦ h.back x (h'.back x hx),
    fun x hx hn hs q hq ↦ (h'.cont x (h.live x hx hn) (fun h'' ↦ hn (h.sub x h'')) hs q hq).trans (h.cont x hx hn hs q hq)⟩

/-- **A stretch without a call** that writes only the frame's ranges `ws`. -/
theorem Hp.step {Ls : List (BitVec 64 × Nat)} {m m' : MachineData} {env : Env} {S : SState}
    (H : Hp c 16 X Ls dr m0 σ m) (hm : Match env S m')
    (hwf : env.WFRo) (h0 : env.mem0 = m.dmem) (hd : env.df = m.df)
    (hb : env.regions[0]? = some (c.base, 74480)) (hwi : ProverX64V3Clmul.Trace.writesIn [0] S = true)
    {ws dr' : List (Nat × Nat)} (hko : keepsBy 0 74480 ws S.mem = true) (hlow : (0, 16) ∈ dr')
    (hws : ∀ ab ∈ ws, ab ∈ dr') {r' : Nat} (hsp : S.reg .rsp = some (.ptr 0 (r' : Int)))
    (hrb : S.reg .rbp = some (.reg .rbp)) (hrg : env.regs .rbp = reg m .rbp := by rfl) :
    Hp c r' X Ls dr' m σ m' ∧ ∀ q, ¬ InRange c.base 74480 q → m'.dmem.get? q = m.dmem.get? q :=
  ⟨⟨H.rebase.ls.walk hm hwf h0 hd hb hwi hko (fun ab hab ↦ List.mem_singleton.mp hab ▸ hlow) hws hsp hrb hrg, H.live, H.offX⟩,
    fun q hq ↦ by
      rw [ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf hwi fun r hr b sz hb' hin ↦ ?_, h0]
      rw [List.mem_singleton] at hr; subst hr; rw [hb] at hb'; cases hb'; exact hq hin⟩

/-- **A walk to a call of `free`, and the call**, on a block `b` of `Ls`: from `st`, the walk's end `st1` at
`free`'s entry, to the return. The frame's words past the ranges the walk wrote are `st1`'s. -/
theorem Hp.walkFree {Ls Ls' : List (BitVec 64 × Nat)} {st1 : MachineState} {m : MachineData} (H : Hp c 16 X Ls dr m0 σ m)
    (hSi : Si + 8 ≤ c.S) (hfree : FreeSpec c.rt Si) {dr' : List (Nat × Nat)}
    (H1 : Hp c 8 X Ls dr' m σ st1.data ∧ ∀ q, ¬ InRange c.base 74480 q → st1.data.dmem.get? q = m.dmem.get? q)
    (hpc : st1.pc = Kraken.label! "free") {ret : Int64} (hret : retOf st1.data = ret) {b : BitVec 64 × Nat}
    (hdi : reg st1.data .rdi = b.1) (hb : b ∈ Ls) (hsub : ∀ x ∈ Ls', x ∈ Ls ∧ x ≠ b) {R : MachineState → Prop}
    (cont : ∀ st' σ', st'.pc = ret → (∀ r, calleeSaved r = true → reg st'.data r = reg st1.data r) →
      Adv c X Ls Ls' dr' σ m σ' st'.data →
      (∀ {o v : Nat}, 16 ≤ o → o + 8 ≤ 74480 → WordAt st1.data.dmem (c.base + BitVec.ofNat 64 o) 8 v →
        WordAt st'.data.dmem (c.base + BitVec.ofNat 64 o) 8 v) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st1 := by
  refine H1.1.rebase.free hSi hfree hpc hdi hb hsub fun st' σ' h1 h2 H2 hl ht hc ↦ ?_
  refine cont st' σ' (h1.trans hret) h2 ⟨H1.1.trans H2 (fun x hx ↦ (hsub x hx).1) (fun _ h ↦ h)
    (fun ab hab ↦ List.mem_singleton.mp hab ▸ H1.1.ls.low), fun x hx ↦ (hsub x hx).1, ht, fun x hx hn ↦ ?_,
    fun x hx ↦ List.mem_of_mem_erase (hl ▸ hx), fun x hx hn hs q hq ↦ ?_⟩ fun h16 ho hw ↦ ?_
  · rw [hl]
    exact (List.mem_erase_of_ne fun h ↦ hn (by rw [h]; exact hb)).mpr hx
  · refine ((hc x hx (fun h ↦ hn (by rw [h]; exact hb)) hs).2 q hq).trans (H1.2 q fun hin ↦ ?_)
    exact hs q hq (H.ls.fr.frame_stk hin)
  · refine H2.ls.word ho (fun i hi ab hab ↦ ?_) hw
    rw [List.mem_singleton] at hab; subst hab
    simp only; omega

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer
