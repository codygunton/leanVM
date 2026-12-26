module

public import Elf.X64.Sym.AccFrame
public import ProverAsm.Commit.X64.Keep.SegFillSeg
public import ProverAsm.Commit.X64.Keep.SegXchg
public import ProverAsm.Commit.X64.Keep.Hashed
public import ProverAsm.Commit.X64.Keep.Hold

/-!
# From `absorb`'s claimed block to `complete`'s entry

`step0In_frame`: a step confined to `Rd` and `Wr`, an instruction or a call of the C library's `memcpy` or `memset`,
leaves every byte outside `Wr` as it was, so a run of such steps does (`frameR`). The step is `step0In` at the runtime
`noRt`, in which no call of `calloc` meets its precondition; it is a step at any runtime (`step0In_noRt`).

After the claim's `xchgb` other claims step, so `absorb`'s facts against its entry no longer hold, and memory already
has the block's flag set. `claim_remake` makes `absorb`'s call again at the memory there with that flag clear
(`unflag`, `AbsorbPreW.clear`), from which `absorb` runs on; `backW_anchor` takes its weak return (`Absorb.BackW`)
back to the first entry.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime
  ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle
  ProverAsm.Contract.Commit.Merkle
open ProverAsm.Commit.X64.Absorb (AbsorbPreW Xa Xn PXs PS Shape Block)
open ProverAsm.Commit.X64.Finish (AtF OutF)

@[expose] public section

/-! ## The frame of a confined run -/

/-- A run whose every step keeps memory outside `Wr` keeps it. -/
theorem frameR {R : MachineState → (MachineState → Prop) → Prop} {Wr : BitVec 64 → Prop}
    (hR : ∀ s P, R s P → R s fun s' ↦ P s' ∧ SameOutside s.data.dmem s'.data.dmem Wr)
    {P : MachineState → Prop} {s : MachineState} (h : Eventually R P s) :
    Eventually R (fun s' ↦ P s' ∧ SameOutside s.data.dmem s'.data.dmem Wr) s := by
  induction h with
  | done s hp => exact .done s ⟨hp, fun _ _ ↦ rfl⟩
  | step s mid hs _ ih =>
    exact .step s _ (hR _ _ hs) fun s1 h1 ↦ (ih s1 h1.1).monoR fun s2 h2 ↦
      ⟨h2.1, fun q hq ↦ (h2.2 q hq).trans (h1.2 q hq)⟩

/-- The runtime of stack budget `b` whose invariant never holds: no call of `calloc` meets its precondition (`RtPre`) in it. -/
def noRt (b : Nat) : Runtime where
  budget := b
  current := 0
  pre _ := True
  Inv _ _ := False
  inv_frame _ _ _ h _ := h
  inv_rec _ _ h := h.elim
  inv_tls _ _ _ h _ := h.elim

/-- A step at `noRt` of a runtime's budget is one at the runtime: it calls no `calloc`. -/
theorem step0In_noRt [Kraken.Labels] {exe : Executable} (rt : Runtime) {Rd Wr : BitVec 64 → Prop} {s : MachineState}
    {P : MachineState → Prop} (h : step0In exe (noRt rt.budget) Rd Wr s P) : step0In exe rt Rd Wr s P := by
  rcases h with h | h | ⟨_, _, _, _, h, _⟩
  exacts [.inl h, .inr (.inl h), h.2.1.elim]

/-- A step at `noRt` of a runtime's budget is one inside a segment of the pool's machine at the runtime. -/
theorem runStepIn_noRt [Kraken.Labels] {exe : Executable} (rt : Runtime) {Rd Wr : BitVec 64 → Prop} {s : MachineState}
    {P : MachineState → Prop} (h : step0In exe (noRt rt.budget) Rd Wr s P) : RunStepIn exe rt Rd Wr s P := by
  rcases h with h | h | ⟨_, _, _, _, h, _⟩
  exacts [.inl h, .inr h, h.2.1.elim]

/-- **A confined step leaves every byte outside `Wr` as it was**: an instruction by `step1Acc_frame`, a call of
`memcpy` or `memset` by its contract. -/
theorem step0In_frame [Host] {b : Nat} {Rd Wr : BitVec 64 → Prop} (s : MachineState) (P : MachineState → Prop)
    (h : step0In Host.exe (noRt b) Rd Wr s P) :
    step0In Host.exe (noRt b) Rd Wr s fun s' ↦ P s' ∧ SameOutside s.data.dmem s'.data.dmem Wr := by
  rcases h with h | (⟨S, hb, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨S, hb, h1, h2, h3, h4, h5, h6⟩ |
    ⟨S, hb, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨S, hb, h1, h2, h3, h4, h5, h6⟩) | ⟨_, _, _, _, h, _⟩
  · exact .inl (step1Acc_iff.mp (step1Acc_frame (step1Acc_iff.mpr h)))
  · refine .inr (.inl (.inl ⟨S, hb, h1, h2, h3, h4, h5, h6, fun s' hr ↦ ⟨h7 s' hr, fun q hq ↦ ?_⟩⟩))
    obtain ⟨-, -, ⟨⟨d, hQ, hs⟩, -⟩, -⟩ := hr
    exact (hs q fun hn ↦ hq (h6 q (.inr hn))).trans (hQ.2.2.1 q fun hn ↦ hq (h6 q (.inl hn)))
  · refine .inr (.inl (.inr (.inl ⟨S, hb, h1, h2, h3, h4, h5, fun s' hr ↦ ⟨h6 s' hr, fun q hq ↦ ?_⟩⟩)))
    obtain ⟨-, -, ⟨⟨d, hQ, hs⟩, -⟩, -⟩ := hr
    exact (hs q fun hn ↦ hq (h5 q (.inr hn))).trans (hQ.2.2.1 q fun hn ↦ hq (h5 q (.inl hn)))
  · refine .inr (.inl (.inr (.inr (.inl ⟨S, hb, h1, h2, h3, h4, h5, h6, fun s' hr ↦ ⟨h7 s' hr, fun q hq ↦ ?_⟩⟩))))
    obtain ⟨-, -, ⟨⟨d, hQ, hs⟩, -⟩, -⟩ := hr
    exact (hs q fun hn ↦ hq (h6 q (.inr hn))).trans (hQ.2.2.1 q fun hn ↦ hq (h6 q (.inl hn)))
  · refine .inr (.inl (.inr (.inr (.inr ⟨S, hb, h1, h2, h3, h4, h5, fun s' hr ↦ ⟨h6 s' hr, fun q hq ↦ ?_⟩⟩))))
    exact hr.2.2.1.2.1 q fun hn ↦ hq (h5 q hn)
  · exact h.2.1.elim

/-! ## `absorb`'s call made again after its claim -/

/-- Memory `M` with the byte at `a` clear. -/
def unflag (M : DataMem) (a : BitVec 64) : DataMem := M.insert a 0

theorem unflag_self (M : DataMem) (a : BitVec 64) : (unflag M a).get? a = some 0 := by
  unfold unflag
  rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert_self]

theorem unflag_ne (M : DataMem) {a q : BitVec 64} (h : q ≠ a) : (unflag M a).get? q = M.get? q := by
  unfold unflag
  simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
  rw [ite_eq_right fun e => h (eq_of_beq e).symm]

theorem kept_unflag (M : DataMem) (a : BitVec 64) : Kept M (unflag M a) := fun q hq => by
  by_cases h : q = a
  · rw [h, unflag_self]; rfl
  · rw [unflag_ne M h]; exact hq

theorem unflag_kept {M : DataMem} {a : BitVec 64} (h : (M.get? a).isSome) : Kept (unflag M a) M := fun q hq => by
  by_cases e : q = a
  · rw [e]; exact h
  · rwa [unflag_ne M e] at hq

section
variable [Host] {rt : Runtime} {S lanes : Nat} {σ : RtState} {B : Builder} {np up : BitVec 64}
  {ups : List (BitVec 64)} {fl : BitVec 64 × Nat} {dn : Nat → Bool} {f : Nat} {xs : List K} {m : MachineData}

omit [Host] in
/-- A flag's byte is one of the builder's buffers'. -/
theorem flag_xa {i : Nat} (hi : i < fl.2) : Xa m B np up ups (some fl) (off fl.1 i) :=
  ⟨fl, by simp [builderRegions], Runtime.inRange_add hi⟩

/-- **`absorb`'s precondition with one flag clear**: from the precondition in memory where flag `i` is set, the
precondition in memory `M'` with that byte `0` and every other byte as it was, its block not done. No other fact
reads the byte: the flags are off the stack, the runtime's memory and its GOT slots, and apart from the rows, the
builder, its nodes and counters, and the tables. -/
theorem _root_.ProverAsm.Commit.X64.Absorb.AbsorbPreW.clear
    (h : AbsorbPreW rt S lanes σ B np up ups (some fl) dn f xs m) {i : Nat} (hi : i < fl.2) {M' : DataMem}
    (h0 : M'.get? (off fl.1 i) = some 0) (hd : ∀ q, q ≠ off fl.1 i → M'.get? q = m.dmem.get? q) :
    AbsorbPreW rt S lanes σ B np up ups (some fl) (fun j => dn j && !(j == i)) f xs { m with dmem := M' } := by
  have hrt := Absorb.apre_rt h
  have hB := Absorb.apre_b h
  have hF := Absorb.apre_flags h
  have hmem : fl ∈ Absorb.aRs m B np up ups (some fl) xs := Absorb.mem_aRs_flags rfl
  obtain ⟨hoff, hown, hgot⟩ := (Absorb.apre_regions h).entry (List.mem_append_left _ hmem)
  have hin : InRange fl.1 fl.2 (off fl.1 i) := Runtime.inRange_add hi
  have hx := flag_xa (m := m) (B := B) (np := np) (up := up) (ups := ups) hi
  have hk : Kept m.dmem M' := fun q hq => by
    by_cases e : q = off fl.1 i
    · rw [e, h0]; rfl
    · rw [hd q e]; exact hq
  have hp : ∀ j < 328, M'.get? (reg m .rdi + BitVec.ofNat 64 j) =
      m.dmem.get? (reg m .rdi + BitVec.ofNat 64 j) := fun j hj =>
    hd _ fun e => (Absorb.p_mine h hj).2.2.2 (e ▸ hx)
  have hxn : ∀ q, Xn m B np up ups q → M'.get? q = m.dmem.get? q := fun q hq =>
    hd _ fun e => Absorb.xn_not_fp h (f := fl.1) (n := fl.2) rfl hi (e ▸ hq)
  -- a region apart from the flags keeps its bytes
  have hap : ∀ (a : BitVec 64) (n : Nat), NoWrap a n → Apart fl.1 fl.2 a n → ∀ j < n,
      M'.get? (a + BitVec.ofNat 64 j) = m.dmem.get? (a + BitVec.ofNat 64 j) :=
    fun a n hnw hap j hj => hd _ fun e =>
      Finish.not_inRange_of_apart hoff.1 hnw hap hi (by
        have h' : InRange a n (off fl.1 i) := by rw [← e]; exact Runtime.inRange_add hj
        exact h')
  -- the clauses that read registers and the direction flag alone, as stated of `m`
  have h1 := Absorb.apre_df h
  have h2 := Absorb.apre_align h
  have h3 := Absorb.apre_len h
  have h4 := Absorb.apre_first h
  have h5 := Absorb.apre_regionsV h
  refine ⟨?_, h1, h2, ?_, fun j hj => hk _ (Absorb.apre_pmap h j hj), ?_, Absorb.apre_leaf h, Absorb.apre_nodes h, h4,
    Absorb.apre_firstN h, h3, ?_, Absorb.apre_lenB h, fun t ht => ?_, ?_, h5⟩
  · obtain ⟨hst, hinv, hla, hso, hgs, hgo⟩ := hrt
    have hst' : StackOk { m with dmem := M' } S := ⟨hst.1, hst.2.1, fun j hj => hk _ (hst.2.2 j hj)⟩
    have hinv' : rt.Inv σ M' := rt.inv_frame _ _ _ hinv fun q hq => hd q fun e => hown i hi (by rw [← e]; exact hq)
    have hla' : LiveApart σ M' :=
      ⟨hla.1, hla.2.1, fun b hb => ⟨fun j hj => hk _ ((hla.2.2 b hb).1 j hj), (hla.2.2 b hb).2⟩⟩
    have hgs' : GotSlots σ M' :=
      gotSlots_same (d := m.dmem) hgs fun l hl j hj => hd _ fun e => hgot l hl j hj (by rw [e]; exact hin)
    exact ⟨hst', hinv', hla', hso, hgs', hgo⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hnodes, -, -, -, -, hol⟩ := id hB
    refine Absorb.builderAt_transport hB rfl rfl rfl rfl rfl (fun j hj _ => hp j hj)
      (fun a ha _ => hxn a (by
        obtain ⟨r, hr, hr'⟩ := ha
        exact ⟨r, List.mem_of_mem_tail hr, hr'⟩)) hk (fun j k v h1 h2 h3 h4 t ht => ?_)
      (Absorb.onceLockAt_of_agree (d := m.dmem) (f := fl.1) (n := fl.2) ?_ (fun j hj => ?_) hk)
    · rw [hxn _ (Absorb.slot_xn h rfl rfl h1 h2 h3 (by rwa [Finish.length_digestBytes] at ht))]
      exact hnodes j k v h1 h2 h3 h4 t ht
    · obtain ⟨w, u0, u8, hm⟩ := hol
      refine ⟨?_, u0, ?_, hm⟩
      · show ProverAsm.Runtime.WordAt _ (off (off (reg m .rdi) 288) 16) 4 0
        simp only [off] at w ⊢; rw [addr_add]; exact w
      · show UsizeAt _ (off (off (reg m .rdi) 288) 8) fl.2
        simp only [off] at u8 ⊢; rw [addr_add]; exact u8
    · simp only [off]; rw [addr_add]; exact hp _ (by omega)
  · obtain ⟨hcut, b, hb, hcb, hbytes, hge⟩ := hF
    refine ⟨hcut, b, hb, hcb, fun j hj => ?_, fun j hj => by simp [hge j hj]⟩
    by_cases e : j = i
    · subst e; simp only [beq_self_eq_true, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact h0
    · have hne : off fl.1 j ≠ off fl.1 i := fun h' => e (by
        have hnw := hoff.1
        unfold NoWrap at hnw
        have := congrArg BitVec.toNat h'
        simp only [off] at this
        rwa [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega), Nat.add_left_cancel_iff] at this)
      rw [hd _ hne, hbytes j hj]
      simp [e]
  · have hxs : KsAt m.dmem (reg m .rdx) xs := Absorb.apre_xs h
    have hxs' : KsAt M' (reg m .rdx) xs := ksAt_agree hxs fun q hq => hd q fun e => by
      have hrow := (Absorb.aRs_off h (r := (reg m .rdx, 8 * xs.length)) List.mem_cons_self).1.1
      have hpw := (Absorb.apre_regions h).pw
      have hapx : Apart (reg m .rdx) (8 * xs.length) fl.1 fl.2 := by
        have hpw' : List.Pairwise (fun r r' : BitVec 64 × Nat => Apart r.1 r.2 r'.1 r'.2)
            ((reg m .rdx, 8 * xs.length) :: builderRegions (reg m .rdi) np up ups (some fl) B) := hpw
        exact (List.pairwise_cons.mp hpw').1 fl (by simp [builderRegions])
      obtain ⟨j, hj, rfl⟩ : ∃ j < 8 * xs.length, q = reg m .rdx + BitVec.ofNat 64 j := ⟨_, hq, eq_add_of_inRange hq⟩
      exact Finish.not_inRange_of_apart hrow hoff.1 hapx hj (e ▸ hin)
    exact hxs'
  · obtain ⟨⟨hb, hal⟩, hm, hnw, hap'⟩ := Absorb.apre_tables h t ht
    have hat : Apart fl.1 fl.2 (Kraken.label! t.1).toBitVec t.2.length :=
      (Absorb.apre_regions h).cross' hmem (List.mem_map.mpr ⟨t, ht, rfl⟩)
    exact ⟨⟨fun j hj => (hap _ _ hnw hat j hj).trans (hb j hj), hal⟩, fun j hj => hk _ (hm j hj), hnw, hap'⟩
  · obtain ⟨⟨hsoff, -, -⟩, hsap⟩ := Absorb.slot_regions h
    obtain ⟨hw, hnw⟩ := Absorb.apre_vtable h
    exact ⟨wordAt_congr (fun j hj => (hap _ _ hsoff.1 (hsap fl hmem) j hj).symm) hw, hnw⟩

end

section
variable [Host] {rt : Runtime} {S lanes : Nat} {σ σA : RtState} {B st0 : Builder} {np up np' up' : BitVec 64}
  {ups ups' : List (BitVec 64)} {fl : BitVec 64 × Nat} {fp : Option (BitVec 64 × Nat)} {dn dn' : Nat → Bool}
  {f f' : Nat} {xs xs' : List K} {m1 : MachineData} {ka : Nat} {g : Nat → BitVec 64} {st : MachineState}

omit [Host] in
/-- The return address's bytes are on the call's stack. -/
theorem ret_on_stack (m : MachineData) (S : Nat) {i : Nat} (hi : i < 8) :
    scratchRet m S (rspOf m + BitVec.ofNat 64 i) := by
  have e : rspOf m + BitVec.ofNat 64 i = rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S + i) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  rw [e]
  exact Runtime.inRange_add (by omega)

/-- The regions of a cut with `absorb`'s regions `rs3`, from the machine's entry facts there. -/
theorem rs3_at {Out : BitVec 64 → Prop} {Hc : (Nat → BitVec 64) → BitVec 64 → Prop} {C : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : At2 ka m1 Absorb.fsz Out Hc C P g st)
    (hrs : C.rs = Absorb.rs3) (hl : C.S.labels.lookup (gotLabel "memcpy") = some 2) :
    C.regions g = [(rspOf m1 - BitVec.ofNat 64 Absorb.fsz, Absorb.fsz + 8), (reg m1 .rdi, 328),
      (gotAddr "memcpy", 8)] := by
  have hb2 : (C.envAt ka g st.data).regions[2]? = some (g 18, 8) := by
    show (C.rs.map fun p => (g p.1, p.2))[2]? = _
    rw [hrs]; rfl
  have h18 : g 18 = gotAddr "memcpy" := by
    rw [← Env.base_eq hb2]; exact (hA.m.labels _ 2 hl)
  show C.rs.map (fun p => (g p.1, p.2)) = _
  rw [hrs, show Absorb.rs3 = [(17, Absorb.fsz + 8), (5, 328), (18, 8)] from rfl]
  simp only [List.map_cons, List.map_nil]
  rw [hA.fixed.base_eq, show (5 : Nat) = Reg64.rdi.idx from rfl, hA.fixed.regs .rdi, h18]

/-- **`absorb`'s call made again right after its claim**: at `cXs` in a call entered at `m1` with only the direction
flag known (`hA`), the return address as at the entry (`hret`), the old flag clear (`h48`), the ghosts' block facts of
a builder `B` (`hsh`, `hbl`, `h27`), and `absorb`'s precondition of `B` at the memory there (`hpre`), the block's flag
set (`hdn`): the call at that memory with the flag clear meets `AbsorbPreW`, and the machine is at `cXs` with `PXs` of
it. -/
theorem claim_remake {Out : BitVec 64 → Prop} {Hc : (Nat → BitVec 64) → BitVec 64 → Prop}
    (hpre : AbsorbPreW rt S lanes σ B np up ups (some fl) dn f xs { m1 with dmem := st.data.dmem })
    (hS : Absorb.fsz ≤ S) (hA : At2 ka m1 Absorb.fsz Out Hc Absorb.cXs (fun _ d => d.df = false) g st)
    (hret : word st.data.dmem (rspOf m1) = g 16) (h48 : low .W8 (g 48) = 0) (hsh : Shape B xs g)
    (hbl : Block B f g) (h27 : (g 27).toNat = f >>> (g 25).toNat) (h24 : fl.2 = (g 24).toNat)
    (hdn : dn (f >>> (g 25).toNat) = true) :
    let m2 : MachineData := { m1 with dmem := unflag st.data.dmem (off fl.1 (f >>> (g 25).toNat)) }
    let dn2 : Nat → Bool := fun j => dn j && !(j == f >>> (g 25).toNat)
    f >>> (g 25).toNat < fl.2 ∧ AbsorbPreW rt S lanes σ B np up ups (some fl) dn2 f xs m2 ∧
      AtF ka m2 Absorb.fsz σ S (Xa m2 B np up ups (some fl)) Absorb.cXs
        (PXs rt S σ m2 (Xa m2 B np up ups (some fl)) (Xn m2 B np up ups) B (some fl) dn2 f xs) g st := by
  intro m2 dn2
  -- the block's flag is one of the flags
  have hi : f >>> (g 25).toNat < fl.2 := by
    obtain ⟨hpow, -, hal, hfn, h24'⟩ := hbl
    rw [h24, h24', Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    rw [hpow] at hal hfn
    have hpos := Nat.two_pow_pos (g 25).toNat
    calc f / 2 ^ (g 25).toNat < (f + 2 ^ (g 25).toNat) / 2 ^ (g 25).toNat := by
          rw [Nat.add_div_right _ hpos]; exact Nat.lt_succ_self _
      _ ≤ _ := Nat.div_le_div_right hfn
  have hpre2 : AbsorbPreW rt S lanes σ B np up ups (some fl) dn2 f xs m2 :=
    hpre.clear hi (unflag_self _ _) fun _ hq => unflag_ne _ hq
  have hrt := Absorb.apre_rt hpre
  have hrt2 := Absorb.apre_rt hpre2
  have hX2 : ∀ a, Xa m2 B np up ups (some fl) a → ¬ scratchRet m2 S a := fun a => Absorb.xa_off hpre2
  have hxa : Xa m2 B np up ups (some fl) (off fl.1 (f >>> (g 25).toNat)) := flag_xa hi
  obtain ⟨-, b, hb, hcb, hbytes, hge⟩ := Absorb.apre_flags hpre
  have hset := hbytes _ hi
  have hkf : Kept m2.dmem st.data.dmem := unflag_kept (by rw [hset]; rfl)
  have hne : ∀ q, q ≠ off fl.1 (f >>> (g 25).toNat) → st.data.dmem.get? q = m2.dmem.get? q :=
    fun q hq => (unflag_ne _ hq).symm
  have hreg := rs3_at hA rfl rfl
  refine ⟨hi, hpre2, ?_⟩
  refine At2.reanchorAt hA cXs_memFree (dA := m2.dmem) (d' := st.data.dmem) (H' := fun _ _ => False)
    (Out' := OutF σ S Absorb.fsz m2 (Xa m2 B np up ups (some fl))) (fun _ h => h) hkf (fun a ha => ?_)
    (fun _ _ _ _ => rfl) ?_ (fun r b n hb _ i hi => ?_) (fun r hr => by simp [Absorb.cXs] at hr) ?_
  · exact hne a fun e => ha (.inr (.inr (.inr (e ▸ hxa))))
  · rw [← hret]
    unfold word
    rw [loadInt_congr (a := rspOf m1) (d := st.data.dmem) (d' := m2.dmem) fun i hi => (hne _ fun e =>
      hX2 _ (e ▸ hxa) (ret_on_stack m2 S hi)).symm]
  · rw [hreg] at hb
    exact (Finish.RegOk.facts hrt2 hS hX2 (Absorb.aregs_ok hpre2 (List.mem_of_getElem? hb)) hi).2
  · -- `PXs` at the remade call
    have hdn2 : dn2 (f >>> (g 25).toNat) = false := by simp [dn2]
    have hdnb : (fun i => dn2 i || i == f >>> (g 25).toNat) = dn := by
      funext i
      by_cases e : i = f >>> (g 25).toNat
      · subst e; simp [hdn]
      · show (dn i && !(i == f >>> (g 25).toNat) || i == f >>> (g 25).toNat) = dn i
        rw [beq_false_of_ne e, Bool.not_false, Bool.and_true, Bool.or_false]
    refine ⟨by rw [h27, hdn2, h48]; rfl, h27, fun _ => ⟨hdn2, fun f0 hf0 => by cases hf0; exact h24, hA.p, hsh, hbl,
      ⟨σ, fl, ⟨hrt.2.1, hrt.2.2.1, hrt.2.2.2.2.1, fun a ho => .inl ho⟩,
        ⟨fun b hb => hb, fun b hb => .inl hb, fun i h1 h2 => ?_, ⟨rfl, rfl⟩⟩, ?_, ?_, fun i hi' => ?_,
        fun h => (by cases h), fun f0 hf0 => (Option.some.inj hf0), fun q _ hn => ?_⟩, fun a ha _ => ?_⟩⟩
    · exact hne _ fun e => (Absorb.p_mine hpre2 (show i < 328 by omega)).2.2.2 (e ▸ hxa)
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, w, u0, u8, hm⟩ := Absorb.apre_b hpre
      refine ⟨?_, u0, ?_, hm⟩
      · show ProverAsm.Runtime.WordAt _ (off (off (reg m1 .rdi) 288) 16) 4 0
        simp only [off] at w ⊢; rw [addr_add]; exact w
      · show UsizeAt _ (off (off (reg m1 .rdi) 288) 8) fl.2
        simp only [off] at u8 ⊢; rw [addr_add]; exact u8
    · exact (Absorb.aRs_off hpre (Absorb.mem_aRs_flags rfl)).1.1
    · have hx := flag_xa (m := m2) (B := B) (np := np) (up := up) (ups := ups) hi'
      refine ⟨.inr (.inr hx), (Absorb.aRs_off hpre (Absorb.mem_aRs_flags rfl)).2 i hi', hX2 _ hx, ?_⟩
      have hb := congrFun hdnb i
      beta_reduce at hb ⊢
      rw [hb]
      exact hbytes i hi'
    · rw [Option.isNone_iff_eq_none] at hn ⊢
      cases e : st.data.dmem.get? q with
      | none => rfl
      | some v =>
        have := kept_unflag st.data.dmem (off fl.1 (f >>> (g 25).toNat)) q (by rw [e]; rfl)
        rw [show (unflag st.data.dmem (off fl.1 (f >>> (g 25).toNat))).get? q = none from hn] at this
        cases this
    · exact hne _ fun e => Absorb.xn_not_fp hpre2 (f := fl.1) (n := fl.2) rfl hi (e ▸ ha)

/-- **`absorb`'s weak return, back at its first entry**: a weak return to `cC` in the call made again at memory `d2`
(`BackW` from `{ m1 with dmem := d2 }`) is one in the call entered at `m1`, when `d2` keeps `m1`'s mapped memory, its
return address, its builder but the `OnceLock` and `memcpy`'s GOT slot. -/
theorem backW_anchor (hpre : AbsorbPreW rt S lanes σA st0 np' up' ups' fp dn' f' xs' m1) (hS : Absorb.fsz ≤ S)
    {d2 : DataMem} (hk : Kept m1.dmem d2)
    (hret : ∀ i < 8, d2.get? (rspOf m1 + BitVec.ofNat 64 i) = m1.dmem.get? (rspOf m1 + BitVec.ofNat 64 i))
    (hbld : ∀ q, InRange (reg m1 .rdi) 328 q → ¬ Absorb.OnceB (reg m1 .rdi) q → d2.get? q = m1.dmem.get? q)
    (hgot : ∀ q, InRange (gotAddr "memcpy") 8 q → d2.get? q = m1.dmem.get? q) {X2 : BitVec 64 → Prop}
    {d : MachineData} {s2 : MachineState}
    (h : Absorb.BackW ka { m1 with dmem := d2 } σ S X2 d s2) :
    Absorb.BackW ka m1 σA S (Xa m1 st0 np' up' ups' fp) d s2 := by
  intro hw
  obtain ⟨g', hA⟩ := h hw
  have hrt := Absorb.apre_rt hpre
  obtain ⟨hS0, hS1⟩ := Finish.stack_facts hrt
  have hX : ∀ a, Xa m1 st0 np' up' ups' fp a → ¬ scratchRet m1 S a := fun a => Absorb.xa_off hpre
  have hreg : Absorb.cC.regions g' = [(rspOf m1 - BitVec.ofNat 64 Absorb.fsz, Absorb.fsz + 8), (reg m1 .rdi, 328),
      (gotAddr "memcpy", 8)] := rs3_at (m1 := { m1 with dmem := d2 }) hA rfl rfl
  have hfacts : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (Absorb.cC.regions g')[r]? = some (b, n) → ∀ i < n,
      (m1.dmem.get? (b + BitVec.ofNat 64 i)).isSome ∧
        ¬ OutF σA S Absorb.fsz m1 (Xa m1 st0 np' up' ups' fp) (b + BitVec.ofNat 64 i) := fun r b n hb i hi => by
    rw [hreg] at hb
    exact Finish.RegOk.facts hrt hS hX (Absorb.aregs_ok hpre (List.mem_of_getElem? hb)) hi
  have hprot : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (Absorb.cC.regions g')[r]? = some (b, n) → ∀ i < n,
      Absorb.absorbProt m1 (b + BitVec.ofNat 64 i) := fun r b n hb i hi => by
    rw [hreg] at hb
    match r, hb with
    | 0, hb => cases hb; exact .inl (Runtime.inRange_add hi)
    | 1, hb => cases hb; exact .inr (.inl (Runtime.inRange_add hi))
    | 2, hb => cases hb; exact .inr (.inr (Runtime.inRange_add hi))
  -- a byte of a region off the dirty ranges is as at the first entry
  have hsame : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (Absorb.cC.regions g')[r]? = some (b, n) → ∀ i < n,
      ¬ InLim (Absorb.cC.envAt ka g' s2.data) Absorb.cC.dirty (b + BitVec.ofNat 64 i) →
      s2.data.dmem.get? (b + BitVec.ofNat 64 i) = d2.get? (b + BitVec.ofNat 64 i) := fun r b n hb i hi hd => by
    refine hA.frame _ fun h' => ?_
    rcases h' with h' | h' | h' | h'
    · exact hd h'
    · exact h'
    · exact hA.outer r b n hb (by simp [Absorb.cC]) i hi h'
    · have hs := hk _ (hfacts r b n hb i hi).1
      unfold Unm at h'
      rw [Option.isNone_iff_eq_none.mp h'] at hs
      cases hs
  have h := At2.reanchorAt hA Absorb.cC_memFree (dA := m1.dmem) (d' := s2.data.dmem)
    (H' := fun g a => InLim (Absorb.cC.envAt ka g s2.data) Absorb.cC.dirty a)
    (Out' := OutF σA S Absorb.fsz m1 (fun a => Xa m1 st0 np' up' ups' fp a ∨ ¬ Absorb.absorbProt m1 a))
    (P' := fun _ d => d.df = false) (fun _ h => h) (fun q hq => hA.kept q (hk q hq)) (fun a ha => ?_)
    (fun _ _ _ _ => rfl) ?_ (fun r b n hb _ i hi ho => ?_) (fun r hr => by simp [Absorb.cC] at hr) hA.p
  · refine ⟨g', { h with frame := h.frame.mono fun a h' => ?_ }⟩
    rcases h' with h' | h' | h' | h'
    exacts [.inl h', .inl h', .inr (.inr (.inl h')), .inr (.inr (.inr h'))]
  · have hd : ¬ InLim (Absorb.cC.envAt ka g' s2.data) Absorb.cC.dirty a := fun h' => ha (.inl h')
    have hp : Absorb.absorbProt m1 a := Classical.byContradiction fun h' => ha (.inr (.inr (.inr (.inr h'))))
    have hr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (Absorb.cC.regions g')[r]? = some (b, n) → InRange b n a →
        s2.data.dmem.get? a = d2.get? a := fun r b n hb hin => by
      obtain ⟨i, hi, rfl⟩ : ∃ i < n, a = b + BitVec.ofNat 64 i := ⟨_, hin, eq_add_of_inRange hin⟩
      exact hsame r b n hb i hi hd
    rcases hp with hp | hp | hp
    · refine (hr 0 _ _ (by rw [hreg]; rfl) hp).trans ?_
      -- off the frame's dirty bytes, the return address
      have hf := toNat_sub_ofNat (x := rspOf m1) (n := Absorb.fsz) (by omega)
      have hp' := (inRange_iff (by rw [hf]; omega)).mp hp
      rw [hf] at hp'
      have hge : (rspOf m1).toNat ≤ a.toNat := Nat.le_of_not_lt fun hlt => hd
        ⟨(0, 0, Absorb.fsz), by simp [Absorb.cC, Absorb.dirtyO], rspOf m1 - BitVec.ofNat 64 Absorb.fsz,
          Absorb.fsz + 8, by show (Absorb.cC.regions g')[0]? = _; rw [hreg]; rfl, by
            rw [hf]; show (rspOf m1).toNat - Absorb.fsz + 0 ≤ a.toNat; omega, by
            rw [hf]; show a.toNat < (rspOf m1).toNat - Absorb.fsz + Absorb.fsz; omega⟩
      obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m1) (a := a) (n := 8) hge (by omega)
      exact hret i hi
    · refine (hr 1 _ _ (by rw [hreg]; rfl) hp).trans (hbld a hp fun ho => hd
        ⟨(1, 288, 312), by simp [Absorb.cC, Absorb.dirtyO], reg m1 .rdi, 328, by
          show (Absorb.cC.regions g')[1]? = _; rw [hreg]; rfl, ho.1, ho.2⟩)
    · exact (hr 2 _ _ (by rw [hreg]; rfl) hp).trans (hgot a hp)
  · refine Eq.trans ?_ hA.fixed.ret.symm
    show word m1.dmem (rspOf m1) = word d2 (rspOf m1)
    unfold word
    rw [loadInt_congr (d := m1.dmem) (d' := d2) hret]
  · rcases ho with ho | ho | ho | ho
    · exact (hfacts r b n hb i hi).2 (.inl ho)
    · exact (hfacts r b n hb i hi).2 (.inr (.inl ho))
    · exact (hfacts r b n hb i hi).2 (.inr (.inr ho))
    · exact ho (hprot r b n hb i hi)

end

/-! ## Fewer tables -/

section
variable {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat}
  {tabs tabs' : List (BitVec 64 × List UInt8)}

/-- The builder's own memory with some of the tables is its own memory with all of them. -/
theorem merkleOwn_tabs (h : ∀ t ∈ tabs', t ∈ tabs) {q : BitVec 64} (hq : MerkleOwn p base units uptr N cut tabs' q) :
    MerkleOwn p base units uptr N cut tabs q :=
  hq.imp_right (·.imp_right (·.imp_right (·.imp_right fun ⟨t, ht, hin⟩ ↦ ⟨t, h t ht, hin⟩)))

/-- **The sink's invariant holds with some of its tables**: `absorb`'s tables are among the job's, which hold the
closure's environment too (`keepTabs`). -/
theorem merkleInv_subset {lh : LeafHasher} {Arena Free : BitVec 64 → Prop} {d : DataMem}
    (h : ∀ t ∈ tabs', t ∈ tabs) (hI : MerkleInv p base units uptr N cut lh tabs Arena Free d) :
    MerkleInv p base units uptr N cut lh tabs' Arena Free d := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hI
  refine ⟨fun q hq ↦ h1 q (merkleOwn_tabs h hq), h2, h3, fun t ht ↦ h4 t (h t ht), fun r hr ↦ h5 r ?_, h6,
    fun r hr t ht ↦ h7 r hr t (h t ht)⟩
  unfold merkleRegions at hr ⊢
  rcases List.mem_append.mp hr with hr | hr
  · exact List.mem_append_left _ hr
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact List.mem_append_right _ (List.mem_map_of_mem (h t ht))

end

/-! ## The boundary after the claim -/

section
variable [Host] {rt : Runtime} {S : Nat} {m : MachineData} {st : MachineState}

/-- The bytes that `absorb` reads back from its entry after the claim: the return address, the builder but its
`OnceLock`, and `memcpy`'s GOT slot, of a sink call entered at `m`. -/
def KeepB (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (rspOf m) 8 q ∨
    (InRange (word m.dmem (reg m .rdi)) 328 q ∧ ¬ Absorb.OnceB (word m.dmem (reg m .rdi)) q) ∨
    InRange (gotAddr "memcpy") 8 q

/-- **A sink call right after the claim of its block**, entered at `m`: the machine right after the swap (`XchgRun`),
the bytes `KeepB` as at the entry. -/
def ClaimRun (rt : Runtime) (S : Nat) (Q : (Nat → BitVec 64) → Prop) (m : MachineData) (st : MachineState) : Prop :=
  XchgRun rt S Q m st ∧ ∀ q, KeepB m q → st.data.dmem.get? q = m.dmem.get? q

/-- **`ClaimRun` survives a change of memory** that keeps mapped memory mapped and the call's stack, the builder but its
`OnceLock` and `memcpy`'s GOT slot (`SinkCodeSteps.stable`). -/
theorem ClaimRun.stable {Q : (Nat → BitVec 64) → Prop} (h : ClaimRun rt S Q m st) {M' : DataMem}
    (hk : Kept st.data.dmem M') (hstk : ∀ q, scratchRet m S q → M'.get? q = st.data.dmem.get? q)
    (hbld : ∀ q, InRange (word m.dmem (reg m .rdi)) 328 q → ¬ Absorb.OnceB (word m.dmem (reg m .rdi)) q →
      M'.get? q = st.data.dmem.get? q)
    (hgot : ∀ q, InRange (gotAddr "memcpy") 8 q → M'.get? q = st.data.dmem.get? q) :
    ClaimRun rt S Q m ⟨{ st.data with dmem := M' }, st.pc⟩ := by
  refine ⟨h.1.stable hk hstk hgot, fun q hq ↦ Eq.trans ?_ (h.2 q hq)⟩
  rcases hq with hq | hq | hq
  · refine hstk q ?_
    rw [eq_add_of_inRange hq]
    exact ret_on_stack m S hq
  · exact hbld q hq.1 hq.2
  · exact hgot q hq

/-- **The ghosts right after the claim**, on the rows `xs` from leaf `f`: those of a builder of `N` leaves cut at `cut`
with the leaf hasher `lh` (`Absorb.Shape`, `Absorb.Block`, which read no more of it), ghost `27` the block's index. -/
def ClaimG (N cut : Nat) (lh : LeafHasher) (f : Nat) (xs : List K) (g : Nat → BitVec 64) : Prop :=
  ∃ B : Builder, B.numLeaves = N ∧ B.cut = cut ∧ B.leaves = lh ∧ Shape B xs g ∧ Block B f g ∧
    (g 27).toNat = f >>> (g 25).toNat

omit [Host] in
/-- **`absorb`'s facts after the swap give the ghosts' facts**, the block not done at the entry: the old flag is clear.
`PXs` gives the block's facts only then. -/
theorem claimG_of_pxs [Kraken.Labels] {σ : RtState} {X Y : BitVec 64 → Prop} {st0 : Builder}
    {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {f : Nat} {xs : List K} {g : Nat → BitVec 64}
    {d : MachineData} (h : PXs rt S σ m X Y st0 fp done f xs g d) (hnd : done (f >>> (g 25).toNat) = false) :
    low .W8 (g 48) = 0 ∧ ClaimG st0.numLeaves st0.cut st0.leaves f xs g := by
  obtain ⟨h48, h27, hPS⟩ := h
  obtain ⟨-, -, -, hsh, hbl, -⟩ := hPS hnd
  refine ⟨?_, st0, rfl, rfl, rfl, hsh, hbl, h27⟩
  rw [h48, h27, hnd]
  rfl

end

section
variable [Host] {rt : Runtime} {S : Nat} {sink : Sink} {j : SinkJob} {J : BitVec 64 → Prop}
  {H : DataMem → List (BitVec 64 × Nat)} {f : Nat} {xs : List K} {m0 : MachineData}

/-- **The boundary after the claim**, task `t` of claim `c`, held `claimed`: the call's precondition at the memory
there, memory representing the model (`R`), the claim holding no task after `t`, and the machine right after the swap
(`ClaimRun`), the old flag clear. -/
def ClaimB (rt : Runtime) (S : Nat) (sink : Sink) (J : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat))
    (j : SinkJob) (f : Nat) (xs : List K) (R : DataMem → DataMem × (Claim → MLoc) → Prop) (cx : Ctx) (N cut : Nat)
    (lh : LeafHasher) (c : Claim) (t : Nat) (m0 : MachineData) (st : MachineState)
    (s : DataMem × (Claim → MLoc)) : Prop :=
  CallF rt S sink J H j f xs m0 st.data.dmem ∧ R st.data.dmem s ∧ (∀ t', t < t' → s.2 c t' = none) ∧
    s.2 c t = some (.claimed (t * 2 ^ cx.sh.b) (cx.rows t)) ∧
    ClaimRun rt S (fun g ↦ low .W8 (g 48) = 0 ∧ ClaimG N cut lh f xs g) m0 st

/-- **`ClaimB` survives another claim's step** (`SinkCodeSteps.stable`), which keeps the builder but its `OnceLock`
(`hbld`, from the two representations: `hdr_otherStep`). -/
theorem ClaimB.stable {R : DataMem → DataMem × (Claim → MLoc) → Prop} {cx : Ctx} {N cut : Nat} {lh : LeafHasher}
    {c : Claim} {t : Nat} {st : MachineState} {s s' : DataMem × (Claim → MLoc)} {T n : Nat}
    {steps : Claim → List (DataMem × MLoc → DataMem × MLoc)}
    (h : ClaimB rt S sink J H j f xs R cx N cut lh c t m0 st s) (ho : OtherStep T n steps c s s') {M' : DataMem}
    (hR : R M' s') (hk : Kept st.data.dmem M')
    (hsame : ∀ q, scratchRet m0 S q ∨ InRange (reg m0 .rdx) (8 * xs.length) q →
      M'.get? q = st.data.dmem.get? q)
    (hbld : ∀ q, InRange (word m0.dmem (reg m0 .rdi)) 328 q → ¬ Absorb.OnceB (word m0.dmem (reg m0 .rdi)) q →
      M'.get? q = st.data.dmem.get? q)
    (hrt : ∀ σ₀, RtAt rt σ₀ st.data.dmem → (∀ b ∈ H st.data.dmem, b ∈ σ₀.live) →
      ∃ σ₁, RtAt rt σ₁ M' ∧ (∀ b ∈ H M', b ∈ σ₁.live) ∧
        (∀ q, σ₁.own q → σ₀.own q ∨ ¬ (scratchRet m0 S q ∨
          InRange (reg m0 .rdx) (8 * xs.length) q ∨ JobByte J H st.data.dmem q)) ∧
        RtFresh j σ₁ M' ∧
        ∀ b ∈ H M', b ∈ H st.data.dmem ∨ ∀ q, InRange b.1 b.2 q → ¬ (scratchRet m0 S q ∨
          InRange (reg m0 .rdx) (8 * xs.length) q)) :
    ClaimB rt S sink J H j f xs R cx N cut lh c t m0 ⟨{ st.data with dmem := M' }, st.pc⟩ s' := by
  obtain ⟨hcf, -, hlater, hpc, hrun⟩ := h
  obtain ⟨hcf', hgot⟩ := CallF.drift hcf hk (fun q hq ↦ hsame q (.inr hq)) hrt
  have hl := otherStep_loc ho
  exact ⟨hcf', hR, fun t' ht' ↦ by rw [hl]; exact hlater t' ht', by rw [hl]; exact hpc,
    hrun.stable hk (fun q hq ↦ hsame q (.inl hq)) hbld hgot⟩

end

end

#guard_axioms frameR
#guard_axioms step0In_frame
#guard_axioms runStepIn_noRt
#guard_axioms Absorb.AbsorbPreW.clear
#guard_axioms claim_remake
#guard_axioms backW_anchor
#guard_axioms merkleInv_subset
#guard_axioms ClaimRun.stable
#guard_axioms claimG_of_pxs
#guard_axioms ClaimB.stable

end ProverAsm.Commit.X64.Keep
