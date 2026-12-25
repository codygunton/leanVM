module

public import ProverX64V3Clmul.Execute.ExecOnce.Steps1
public import ProverX64V3Clmul.Execute.ExecOnce.Statics

/-!
# `execute_once` (x86-64): the entry's facts from the contract's precondition (part of the glue)

The glue from `ExecuteOncePre` (`ProverAsm/Contract/Prove/ExecuteOnce.lean`) to the facts the walk
takes (`Entry`, `Entry1`), for the pieces that have a source:

- `Entry1.of_program`: `Entry1` from the program's laws (`ProgramIn`, which `ProgramLaws.program`
  gives from `PR.programAt`): the ops' length at `16` (`VecIn`'s header) with `4 n` below `2^64`
  (the ops' buffer does not wrap), and the hint map's items at `96` with `32 h` below `2^64` (the
  `t`th full bucket ends `32 (j_t + 1)` bytes below the control bytes, `j_t ≥ t`: `fullPos_ge`);
- `Entry.errBytes_of_statics`, `Entry.errAreas_of_statics`: `Entry.errBytes` and `Entry.errAreas`
  from `ExecOnceStatics` at the call's stack (the strings `ExecError::new` reads are among
  `segRunImageRegions`);
- `Entry.tmpl_of_statics`: `Entry.tmpl` from `ExecOnceStatics`' own read-only data (`ExecOnceRo`);
- `Entry.sites_of_program`: `Entry.sites`' first half, the sites (`ProgramIn`).

`Entry`'s other fields, with `c` the call `⟨rt, S - frameSize, σ, witness names, main_frame, m⟩`:
`ok`, `df`, `len` are `ExecuteOncePre`'s (`RtPre` at `S`, the flag, RCX); `align` is
`ProveFrame`'s first conjunct; `res`, `vec`, `prog`, `pub` follow from `CallerObjs` (mapped, not
wrapping, none of the runtime's, off `scratchRet m S`); `mf` from `ProgramIn`; `witNw`, `wit` and
`names` from `SliceAt`, `ElemIn` and `WitnessIn`'s blocks. These have no source in
`ExecuteOncePre` and stay open (producer: `execute_with`'s glue, from `prove`'s entry):
`resGot`/`vecGot` (the slot and the `Vec` apart from the GOT slots), `disj` (the four objects
pairwise apart) and `nameLen` (each witness name below `2^63` bytes: `ValidInput`'s encoding
bounds it by `nameBytes`' length, below `2^32`, through `Shim.start_okOr`'s `witness = x.adv.streams`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.End (ProgramIn HintMapIn fullPos)
open ProverX64V3Clmul.Execute.SegRun (Fr)

public section

/-! ## The hint map's size -/

/-- A strictly increasing list of numbers at least `k` has its `t`th at least `k + t`. -/
theorem pairwise_lt_ge : ∀ (l : List Nat) (k : Nat), l.Pairwise (· < ·) → (∀ x ∈ l, k ≤ x) →
    ∀ t (ht : t < l.length), k + t ≤ l[t]
  | [], _, _, _, t, ht => absurd ht (by simp)
  | x :: l, k, _, hk, 0, _ => by simpa using hk x (by simp)
  | x :: l, k, hp, hk, t + 1, ht => by
    rw [List.pairwise_cons] at hp
    have hx := hk x (by simp)
    have := pairwise_lt_ge l (k + 1) hp.2 (fun y hy => by have := hp.1 y hy; omega) t
      (by simpa using ht)
    simp only [List.getElem_cons_succ]
    omega

/-- The `t`th full position is at least `t`. -/
theorem fullPos_ge {d : DataMem} {ctrl : BitVec 64} {n t : Nat} (ht : t < (fullPos d ctrl n).length) :
    t ≤ (fullPos d ctrl n).getD t 0 := by
  have hp : (fullPos d ctrl n).Pairwise (· < ·) :=
    List.Pairwise.filter _ (List.pairwise_lt_range (n := n))
  have := pairwise_lt_ge _ 0 hp (fun _ _ => Nat.zero_le _) t ht
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
  omega

/-- **`Entry1` from the program's laws**. -/
theorem Entry1.of_program [Kraken.Labels] {c : Call} {R : BitVec 64 → Prop}
    {p : ProverAsm.Model.Shim.Program} (hP : ProgramIn R c.m0.dmem c.prog p) :
    Entry1 c p.decoded.prog.length p.decoded.hints.length := by
  obtain ⟨⟨hv, hhdr, -, hnw, -⟩, ⟨ctrl, n, -, hh, hne⟩, -⟩ := hP
  refine ⟨hhdr.2.2.1, ?_, hh, ?_⟩
  · unfold NoWrap at hnw
    rcases Nat.eq_zero_or_pos p.decoded.prog.length with h0 | h0
    · rw [h0]; simpa using Nat.two_pow_pos 64
    · omega
  · by_cases h0 : p.decoded.hints = []
    · rw [h0]; simpa using Nat.two_pow_pos 64
    · obtain ⟨-, -, -, -, -, hlen, hb⟩ := hne h0
      have hpos : 0 < p.decoded.hints.length := List.length_pos_of_ne_nil h0
      have h1 := (hb (p.decoded.hints.length - 1) (by omega)).1
      have h2 := fullPos_ge (d := c.m0.dmem) (ctrl := ctrl) (n := n)
        (t := p.decoded.hints.length - 1) (by omega)
      have h3 := ctrl.isLt
      have h4 : 32 * p.decoded.hints.length ≤
          32 * ((fullPos c.m0.dmem ctrl n).getD (p.decoded.hints.length - 1) 0 + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      omega

/-! ## The strings `ExecError::new` reads, from the image's statics -/

theorem errConstRegions_sub [Kraken.Labels] {r : Region} (hr : r ∈ errConstRegions) :
    r ∈ segRunImageRegions := by
  unfold segRunImageRegions
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr))

/-- `Entry.errBytes`. -/
theorem Entry.errBytes_of_statics [Host] {c : Call} {stk : Region} {objs : List Region}
    (h : ExecOnceStatics c.σ c.m0.dmem stk objs) : ErrBytesAt c.m0.dmem :=
  h.image.errBytes

/-- `Entry.errAreas`, from the statics at the contract's stack (`c.S + frameSize` bytes). -/
theorem Entry.errAreas_of_statics [Host] {c : Call} {objs : List Region}
    (h : ExecOnceStatics c.σ c.m0.dmem (stackRegion c.m0 (c.S + frameSize)) objs) :
    ∀ r ∈ errConstRegions, c.fr.Area r.1 r.2 := fun r hr => by
  have hs := errConstRegions_sub hr
  exact ⟨h.mapped r hs, h.noWrap r hs, Apart.symm' (h.offStack r hs),
    fun i hi => h.notOwned _ ⟨r, hs, inRange_of_lt (h.noWrap r hs) hi⟩⟩

/-- `Entry.tmpl`, from the statics' own read-only data at the contract's stack. -/
theorem Entry.tmpl_of_statics [Host] {c : Call} {objs : List Region}
    (h : ExecOnceStatics c.σ c.m0.dmem (stackRegion c.m0 (c.S + frameSize)) objs) :
    c.fr.Area (addrOf twiceTemplateLabel) twiceTemplateBytes.length ∧
      BytesAt c.m0.dmem (addrOf twiceTemplateLabel) twiceTemplateBytes := by
  have hr : (addrOf twiceTemplateLabel, twiceTemplateBytes.length) ∈ execOnceRoRegions :=
    List.mem_singleton_self _
  have hnw := h.ro.noWrap _ hr
  refine ⟨⟨fun i hi => ?_, hnw, Apart.symm' (h.ro.offStack _ hr),
    fun i hi => h.ro.notOwned _ ⟨_, hr, inRange_of_lt hnw hi⟩⟩, h.ro.tmpl⟩
  rw [h.ro.tmpl i hi]
  rfl

/-- `Entry.sites`' first half. -/
theorem Entry.sites_of_program [Kraken.Labels] {c : Call} {R : BitVec 64 → Prop}
    {p : ProverAsm.Model.Shim.Program} (hP : ProgramIn R c.m0.dmem c.prog p) :
    SegWalk.SitesAt c.m0.dmem c.prog ∧ ∀ q, SegWalk.sitesFoot c.m0.dmem c.prog q → R q :=
  ⟨hP.2.2.2.2.1, hP.2.2.2.2.2⟩

end

end ProverX64V3Clmul.Execute.ExecOnce
