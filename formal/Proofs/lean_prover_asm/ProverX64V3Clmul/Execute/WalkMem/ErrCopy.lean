module

public import ProverX64V3Clmul.Execute.WalkMem.Handler
public import ProverX64V3Clmul.Execute.WalkMem.Callees
public import ProverX64V3Clmul.Execute.WalkMem.CellStore
public import ProverAsm.Runtime.Bytes
public import Elf.X64.Sym.Cfg.Frame

/-!
# `walk::<Mem>`'s handlers: the error copied to the result (x86-64)

A handler that fails calls `ExecError::new` (or `Mem::conflict`, `Mem::spread`) into a frame
buffer (`NewErrAt`), then copies its 104 bytes to the walk's result (`.LBB484_1029`,
`.LBB484_1031`) and jumps to the error exit (`.LBB484_1099`, 7658), where `HintPost`/`OpPost` ask
`ErrAt` at the result. `ErrAt.of_copyF`: the copy of a `NewErrAt` is an `ErrAt` that owns the site's block and
the fault's (`FaultOwns`); `ErrAt.of_copy`: for a fault's tag that is not `5`, the site's alone. `ErrIs.of_copy`: it is the model's error, given its fault's tag and its pc. `ErrFor` carries
both words from an exit to the handler's end, where `ErrFor.errIs` names the error.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun (ErrAt ErrIs)
open ProverX64V3Clmul.Execute.SegWalk (NewErrAt NewStringAt errBytes)

@[expose] public section

/-- **A word copied**: the `n` bytes at `o` of `a`, copied to `o` of `a'`, hold the word they held. -/
theorem wordAt_copy {d d' : DataMem} {a a' : BitVec 64} {o n v : Nat}
    (hc : ∀ i < n, d'.get? (a' + BitVec.ofNat 64 (o + i)) = d.get? (a + BitVec.ofNat 64 (o + i)))
    (hw : WordAt d (a + BitVec.ofNat 64 o) n v) : WordAt d' (a' + BitVec.ofNat 64 o) n v := by
  have he : ∀ i < n, d'.get? (a' + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      d.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hc i hi
  refine ⟨fun i hi ↦ by rw [he i hi]; exact hw.1 i hi, ?_⟩
  rw [← hw.2]
  unfold wordOf
  congr 1
  exact List.map_congr_left fun i hi ↦ by rw [he i (List.mem_range.mp hi)]

/-- **The fault at `a`, of the tag `t`, owns the blocks `ef`**: the message's `String` (at `8`) of a `Witness` (tag `5`), else none. -/
def FaultOwns (d : DataMem) (a : BitVec 64) (t : Nat) (ef : List Region) : Prop :=
  WordAt d a 4 t ∧ ((t ≠ 5 ∧ ef = []) ∨ (t = 5 ∧ NewStringAt d (a + 8#64) ef))

/-- **A fault copied** owns the same blocks. -/
theorem FaultOwns.of_copy {d d' : DataMem} {a a' : BitVec 64} {t : Nat} {ef : List Region} (h : FaultOwns d a t ef)
    (hc : ∀ i < 72, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : FaultOwns d' a' t ef := by
  have cp : ∀ {o n v : Nat}, o + n ≤ 72 → WordAt d (a + BitVec.ofNat 64 o) n v → WordAt d' (a' + BitVec.ofNat 64 o) n v :=
    fun hle hw ↦ wordAt_copy (fun i hi ↦ hc _ (by omega)) hw
  have e16 : ∀ x : BitVec 64, x + 8#64 + 8#64 = x + BitVec.ofNat 64 16 := fun x ↦ by rw [BitVec.add_assoc]; rfl
  obtain ⟨ht, hs⟩ := h
  have hs' : (t ≠ 5 ∧ ef = []) ∨ (t = 5 ∧ NewStringAt d' (a' + 8#64) ef) := by
    rcases hs with h5 | ⟨h5, cap, ptr, h1, h2, h3, h4⟩
    · exact .inl h5
    · rw [e16] at h3
      exact .inr ⟨h5, cap, ptr, cp (by decide) h1, h2, by rw [e16]; exact cp (by decide) h3, h4⟩
  refine ⟨?_, hs'⟩
  have := cp (o := 0) (n := 4) (v := t) (by decide) (by rwa [BitVec.add_zero])
  rwa [BitVec.add_zero] at this

/-- **The error copied**: memory whose 104 bytes at `res` are those of a `NewErrAt` at `out` owning `eb`, its fault owning
`ef` at other addresses, holds the `ErrAt` at `res`, owning both. -/
theorem ErrAt.of_copyF {d d' : DataMem} {out res : BitVec 64} {f : Nat → Option UInt8}
    {pc t : Nat} {eb ef : List Region} (h : NewErrAt d out f pc eb) (hF : FaultOwns d (out + 24#64) t ef)
    (hne : ∀ b ∈ eb, ∀ x ∈ ef, b.1 ≠ x.1)
    (hc : ∀ i < errBytes, d'.get? (res + BitVec.ofNat 64 i) = d.get? (out + BitVec.ofNat 64 i)) :
    ErrAt d' res (eb ++ ef) := by
  obtain ⟨cap, ptr, hcap, hlt, hptr, heb, -, -⟩ := h
  have cp : ∀ {o n v : Nat}, o + n ≤ errBytes → WordAt d (out + BitVec.ofNat 64 o) n v →
      WordAt d' (res + BitVec.ofNat 64 o) n v := fun hle hw ↦
    wordAt_copy (fun i hi ↦ hc _ (by omega)) hw
  have h0 : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := fun a ↦ BitVec.add_zero a
  have hcap' := cp (o := 0) (n := 8) (v := cap) (by decide) (by rw [h0]; exact hcap)
  rw [h0] at hcap'
  have h8 := cp (o := 8) (n := 8) (v := ptr) (by decide) hptr
  have h24 := cp (o := 24) (n := 4) (v := t) (by decide) hF.1
  rcases hF.2 with ⟨h5, rfl⟩ | ⟨rfl, cap', ptr', h32, -, h40, hef⟩
  · refine ⟨cap, ptr, t, 0, 0, hcap', hlt, h8, h24, fun h ↦ absurd h h5, fun _ h ↦ absurd h h5, ?_⟩
    rcases heb with ⟨rfl, rfl⟩ | ⟨hc, rfl⟩
    · simp
    · simp [hc]
  · have e32 : out + 24#64 + 8#64 = out + BitVec.ofNat 64 32 := by rw [BitVec.add_assoc]; rfl
    have e40 : out + BitVec.ofNat 64 32 + 8#64 = out + BitVec.ofNat 64 40 := by rw [BitVec.add_assoc]; rfl
    rw [e32] at h32 h40
    rw [e40] at h40
    refine ⟨cap, ptr, 5, cap', ptr', hcap', hlt, h8, h24, fun _ ↦ ⟨cp (by decide) h32, cp (by decide) h40⟩, fun hc1 _ hc2 he ↦ ?_, ?_⟩
    · rcases heb with ⟨h, -⟩ | ⟨-, rfl⟩
      · exact hc1 h
      rcases hef with ⟨h, -⟩ | ⟨-, rfl⟩
      · exact hc2 h
      exact hne _ (List.mem_singleton_self _) _ (List.mem_singleton_self _) (congrArg (BitVec.ofNat 64) he)
    · rcases heb with ⟨rfl, rfl⟩ | ⟨hc1, rfl⟩ <;> rcases hef with ⟨rfl, rfl⟩ | ⟨hc2, rfl⟩ <;> simp [*]

/-- **The error copied**: memory whose 104 bytes at `res` are those of a `NewErrAt` at `out`, its
fault's tag `t` not `5`, holds the `ErrAt` at `res`, owning the same block. -/
theorem ErrAt.of_copy {d d' : DataMem} {out res : BitVec 64} {f : Nat → Option UInt8}
    {pc t : Nat} {eb : List Region} (h : NewErrAt d out f pc eb)
    (ht : WordAt d (out + 24#64) 4 t) (h5 : t ≠ 5)
    (hc : ∀ i < errBytes, d'.get? (res + BitVec.ofNat 64 i) = d.get? (out + BitVec.ofNat 64 i)) :
    ErrAt d' res eb := by
  have := ErrAt.of_copyF h ⟨ht, .inl ⟨h5, rfl⟩⟩ (fun _ _ _ h ↦ absurd h List.not_mem_nil) hc
  rwa [List.append_nil] at this

/-- **Which error was copied**: memory whose 104 bytes at `res` are those of a `NewErrAt` at `out`
of the `pc` `e.pc`, its fault's tag `t` the variant of `e`'s fault, holds `e` at `res`. -/
theorem ErrIs.of_copy {d d' : DataMem} {out res : BitVec 64} {f : Nat → Option UInt8}
    {pc t : Nat} {eb : List Region} (h : NewErrAt d out f pc eb)
    (ht : WordAt d (out + 24#64) 4 t)
    (hc : ∀ i < errBytes, d'.get? (res + BitVec.ofNat 64 i) = d.get? (out + BitVec.ofNat 64 i))
    {e : ProverAsm.Model.Execute.ExecError} (hte : t = SegWalk.faultTag e.fault) (hpe : pc = e.pc) :
    ErrIs d' res e := by
  obtain ⟨-, -, -, -, -, -, -, h96⟩ := h
  have cp : ∀ {o v : Nat}, o + 4 ≤ errBytes → WordAt d (out + BitVec.ofNat 64 o) 4 v →
      WordAt d' (res + BitVec.ofNat 64 o) 4 v := fun hle hw ↦
    wordAt_copy (fun i hi ↦ hc _ (by omega)) hw
  unfold ErrIs
  rw [show 8 * 3 = 24 from rfl, show 8 * 12 = 96 from rfl]
  refine ⟨?_, ?_⟩
  · rw [wordOf_eight_mod, (cp (o := 24) (by decide) ht).2, hte]
  · rw [wordOf_eight_mod, (cp (o := 96) (by decide) h96).2, hpe]

/-- The error's words where memory agrees on its bytes. -/
theorem wordOf_of_agree {d d' : DataMem} {a : BitVec 64}
    (hag : ∀ p, InRange a errBytes p → d'.get? p = d.get? p) {o : Nat} (ho : o + 8 ≤ errBytes) :
    wordOf d' (a + BitVec.ofNat 64 o) 8 = wordOf d (a + BitVec.ofNat 64 o) 8 := by
  unfold wordOf
  congr 1
  refine List.map_congr_left fun i hi ↦ ?_
  have hi' := List.mem_range.mp hi
  have : errBytes = 104 := rfl
  rw [hag _ (by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ProverX64V3Clmul.Hints.inRange_off0 (by omega))]

/-- **Memory agreeing on the error's bytes** holds the same error. -/
theorem ErrIs.of_agree {d d' : DataMem} {a : BitVec 64} {e : ProverAsm.Model.Execute.ExecError}
    (h : ErrIs d a e) (hag : ∀ p, InRange a errBytes p → d'.get? p = d.get? p) : ErrIs d' a e := by
  unfold ErrIs at h ⊢
  rw [wordOf_of_agree hag (o := 8 * 3) (by decide), wordOf_of_agree hag (o := 8 * 12) (by decide)]
  exact h

/-- **`pc` is the pass's pc**, where its words are in place. -/
def Ctx.PcIs (c : Ctx) (pc : Nat) : Prop := ∀ q, c.pc = some q → pc = q

/-- **The error is the model's**, the pass's pc `pc` and the tag `t` the fault `f`'s. -/
theorem ErrFor.errIs {c : Ctx} {d : DataMem} {eb : List Region} {t : Nat} (h : ErrFor c d eb t)
    {pc : Nat} (hpc : c.pc = some pc) {f : ProverAsm.Model.Execute.Fault}
    (ht : t = SegWalk.faultTag f) : ErrIs d c.res ⟨pc, f⟩ :=
  ⟨(h.2 pc hpc).1.trans ht, (h.2 pc hpc).2⟩

/-- The same error under an equal tag. -/
theorem ErrFor.congr {c : Ctx} {d : DataMem} {eb : List Region} {t t' : Nat} (h : ErrFor c d eb t)
    (e : t = t') : ErrFor c d eb t' := e ▸ h

/-- **The named error where memory agrees on its bytes** (`hA`: the error itself, moved). -/
theorem ErrFor.of_agree {c : Ctx} {d d' : DataMem} {eb : List Region} {t : Nat}
    (h : ErrFor c d eb t) (hA : ErrAt d' c.res eb)
    (hag : ∀ p, InRange c.res errBytes p → d'.get? p = d.get? p) : ErrFor c d' eb t :=
  ⟨hA, fun q hq ↦ by
    rw [wordOf_of_agree hag (o := 8 * 3) (by decide), wordOf_of_agree hag (o := 8 * 12) (by decide)]
    exact h.2 q hq⟩

section
open ProverAsm.Model.Execute (Mem Fault)
open ProverAsm.Model.Hints (GPow)
variable {x x' : Mem GPow} {a : Nat} {v : LeanVM.Parameters.E} {e : Fault}

/-- **A store fails with a conflict**, tag `0`. -/
theorem store_tag (h : x.store a v = .error e) : 0 = SegWalk.faultTag e := by
  unfold Mem.store at h
  simp only at h
  by_cases hn : ((x.ensure a).cells a).state = .written ∧ ((x.ensure a).cells a).word ≠ v
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hn)] at h
    cases h
    rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hn)] at h
    cases h

theorem spreadTo_tag (ps : List Nat) : ∀ {todo : List Nat} {x : Mem GPow},
    Mem.spreadTo v ps (todo, x) = .error e → 0 = SegWalk.faultTag e := by
  induction ps with
  | nil => intro todo x h; cases h
  | cons p ps ih =>
    intro todo x h
    cases hs : x.store p v with
    | error f =>
      have h' : (Except.error f : Except Fault (List Nat × Mem GPow)) = .error e := by
        rw [← h, Mem.spreadTo, hs]; rfl
      cases h'
      exact store_tag hs
    | ok q =>
      obtain ⟨l, x'⟩ := q
      refine ih (todo := if l then p :: todo else todo) (x := x') ?_
      rw [← h, Mem.spreadTo, hs]
      rfl

theorem spreadLoop_tag (n : Nat) : ∀ {todo : List Nat} {x : Mem GPow},
    Mem.spreadLoop v n todo x = .error e → 0 = SegWalk.faultTag e := by
  induction n with
  | zero => intro todo x h; cases h
  | succ n ih =>
    intro todo x h
    cases todo with
    | nil => cases h
    | cons c todo =>
      cases hs : Mem.spreadTo v (x.links c) (todo, x.setLinks c []) with
      | error f =>
        have h' : (Except.error f : Except Fault (Mem GPow)) = .error e := by
          rw [← h, Mem.spreadLoop, hs]; rfl
        cases h'
        exact spreadTo_tag _ hs
      | ok q =>
        obtain ⟨todo', x'⟩ := q
        refine ih (todo := todo') (x := x') ?_
        rw [← h, Mem.spreadLoop, hs]
        rfl

/-- **A spread fails with a conflict**, tag `0`. -/
theorem spread_tag (h : x.spread a v = .error e) : 0 = SegWalk.faultTag e :=
  spreadLoop_tag _ (by unfold Mem.spread at h; exact h)

/-- **A put fails with a conflict**, tag `0`. -/
theorem put_tag (h : x.put a v = .error e) : 0 = SegWalk.faultTag e := by
  cases hs : x.store a v with
  | error f =>
    have h' : (Except.error f : Except Fault (Mem GPow)) = .error e := by
      rw [← h, Mem.put, hs]; rfl
    cases h'
    exact store_tag hs
  | ok q =>
    obtain ⟨l, x'⟩ := q
    cases l with
    | true =>
      refine spread_tag (x := x') (a := a) (v := v) ?_
      rw [← h, Mem.put, hs]
      rfl
    | false =>
      have h' : (Except.ok x' : Except Fault (Mem GPow)) = .error e := by
        rw [← h, Mem.put, hs]; rfl
      cases h'

end

/-- **The error copied to the result** (`ErrAt.of_copyF`), named: its tag `t`, its pc the pass's. -/
theorem ErrFor.of_copyF {c : Ctx} {d d' : DataMem} {out : BitVec 64} {f : Nat → Option UInt8}
    {pc t : Nat} {eb ef : List Region} (h : NewErrAt d out f pc eb)
    (hF : FaultOwns d (out + 24#64) t ef) (hne : ∀ b ∈ eb, ∀ x ∈ ef, b.1 ≠ x.1) (hpc : c.PcIs pc)
    (hc : ∀ i < errBytes, d'.get? (c.res + BitVec.ofNat 64 i) = d.get? (out + BitVec.ofNat 64 i)) :
    ErrFor c d' (eb ++ ef) t := by
  refine ⟨ErrAt.of_copyF h hF hne hc, fun q hq ↦ ?_⟩
  obtain ⟨-, -, -, -, -, -, -, h96⟩ := h
  have cp : ∀ {o v : Nat}, o + 4 ≤ errBytes → WordAt d (out + BitVec.ofNat 64 o) 4 v →
      WordAt d' (c.res + BitVec.ofNat 64 o) 4 v := fun hle hw ↦
    wordAt_copy (fun i hi ↦ hc _ (by omega)) hw
  rw [show 8 * 3 = 24 from rfl, show 8 * 12 = 96 from rfl]
  refine ⟨?_, ?_⟩
  · rw [wordOf_eight_mod, (cp (o := 24) (by decide) hF.1).2]
  · rw [wordOf_eight_mod, (cp (o := 96) (by decide) h96).2, hpc q hq]

/-- **`ErrFor.of_copyF`** for a fault that owns nothing (its tag not `5`). -/
theorem ErrFor.of_copy {c : Ctx} {d d' : DataMem} {out : BitVec 64} {f : Nat → Option UInt8}
    {pc t : Nat} {eb : List Region} (h : NewErrAt d out f pc eb)
    (ht : WordAt d (out + 24#64) 4 t) (h5 : t ≠ 5) (hpc : c.PcIs pc)
    (hc : ∀ i < errBytes, d'.get? (c.res + BitVec.ofNat 64 i) = d.get? (out + BitVec.ofNat 64 i)) :
    ErrFor c d' eb t := by
  have := ErrFor.of_copyF h ⟨ht, .inl ⟨h5, rfl⟩⟩ (fun _ _ _ h ↦ absurd h List.not_mem_nil) hpc hc
  rwa [List.append_nil] at this

/-! ## A walk's copy of frame bytes -/

/-- A written byte is region `0`'s byte at `o + i`: the write is a load of region `0` at `o'`, its
byte `t` of `n' ≤ 8`, `o' + t = o + i`. -/
def copyByteOk (x : Option (Sym × Nat)) (o i : Nat) : Bool :=
  match x with
  | some (.load r' o' n', t) => r' == 0 && o' + t == o + i && decide (t < n') && decide (n' ≤ 8)
  | _ => false

/-- **A walk copied `n` bytes** of region `0` from `o` to region `r` from `d`. -/
def copiesAt (mem : List Write) (r d n o : Nat) : Bool :=
  (List.range n).all fun i ↦ copyByteOk (findWrite r (d + i) mem) o i

theorem copyByteOk_spec {x : Option (Sym × Nat)} {o i : Nat} (h : copyByteOk x o i = true) :
    ∃ o' n' t, x = some (.load 0 o' n', t) ∧ o' + t = o + i ∧ t < n' ∧ n' ≤ 8 := by
  unfold copyByteOk at h
  split at h
  · rename_i r' o' n' t
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩ := h
    exact ⟨o', n', t, rfl, h1, h2, h3⟩
  · cases h

/-- **The copied bytes**: a leaf that `copiesAt` region `r` from `d` holds there region `0`'s
bytes from `o` as they were (mapped). -/
theorem Match.copy_bytes [Kraken.Labels] {env : Env} {S : SState} {m' : MachineData}
    (hm : Match env S m') {r d n o : Nat} (hok : copiesAt S.mem r d n o = true) {b : BitVec 64}
    {sz : Nat} (hb : env.regions[r]? = some (b, sz)) (hn : d + n ≤ sz)
    (hmap : ∀ i < n, (env.mem0.get? (env.base 0 + BitVec.ofNat 64 (o + i))).isSome) :
    ∀ i < n, m'.dmem.get? (b + BitVec.ofNat 64 (d + i)) =
      env.mem0.get? (env.base 0 + BitVec.ofNat 64 (o + i)) := by
  intro i hi
  obtain ⟨o', n', t, hf, hot, ht, hn8⟩ :=
    copyByteOk_spec (List.all_eq_true.mp hok i (List.mem_range.mpr hi))
  rw [hm.mem r b sz hb (d + i) (by omega)]
  unfold memByte
  rw [hf]
  show some (Sym.byteOf (env.load 0 o' n') t) = _
  rw [byteOf_load ht hn8, hot]
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hmap i hi)
  rw [hx]; rfl

/-- **A register's bytes written**: a leaf whose newest writes to region `r`'s bytes `d + i` are
register `x`'s byte `i` holds them. -/
theorem Match.reg_bytes [Kraken.Labels] {env : Env} {S : SState} {m' : MachineData}
    (hm : Match env S m') {r d n : Nat} {x : Reg64} {b : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (b, sz)) (hn : d + n ≤ sz)
    (hw : ∀ i < n, findWrite r (d + i) S.mem = some (.reg x, i)) :
    ∀ i < n, m'.dmem.get? (b + BitVec.ofNat 64 (d + i)) = some (Sym.byteOf (env.regs x) i) := by
  intro i hi
  rw [hm.mem r b sz hb (d + i) (by omega)]
  unfold memByte
  rw [hw i hi]
  rfl
end

end ProverX64V3Clmul.Execute.WalkMem
