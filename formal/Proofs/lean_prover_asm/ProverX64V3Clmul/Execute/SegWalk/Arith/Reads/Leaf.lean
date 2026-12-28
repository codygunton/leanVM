module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Plan
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Next

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `reads`: a cut's machine as numbers

- `RC.From`: the goal from a cut under its facts;
- `cut_rsp`: RSP at a cut is `R`;
- `R_add`, `frame_nat`, `inRange_nat`: a frame range's bytes as numbers;
- `frame_word`: a known word of the frame at a cut;
- `keep_frame`: a frame byte in no dirty range is the piece's entry's;
- `write_word`, `write_same`: a leaf's exact writes (`wrOk`), its words and the bytes it keeps.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Reads

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (sub8_add out_frame)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **The goal from cut `B`** under its facts `q`. -/
def RC.From [Host] (ρ : RunCfg) (k : Nat) (r : RC) (B : Cut2) (q : (Nat → BitVec 64) → MachineData → Prop) :
    Prop :=
  ∀ g st, r.At k B q g st → Eventually ρ.tr (r.Goal ρ k) st

end

public section

/-- A byte at least `a` and below `a + k`, as numbers, is in the `k` bytes from `a`. -/
theorem inRange_nat {a p : BitVec 64} {k : Nat} (h1 : a.toNat ≤ p.toNat)
    (h2 : p.toNat < a.toNat + k) : InRange a k p := by
  unfold InRange
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h1)]
  omega

/-! ## A leaf's writes -/

section

variable [Kraken.Labels] {env : Env} {S : SState} {d : MachineData} {ws : List Write}

/-- **A leaf's exact writes keep the rest**: memory outside their ranges is the cut's. -/
theorem write_same (hm : Match env S d) (hwf : env.WFRo) (hw : wrOk S ws = true) :
    SameOutside env.mem0 d.dmem (InLim env (ws.map fun w ↦ (w.r, w.off, w.off + w.n))) := by
  simp only [wrOk, Bool.and_eq_true] at hw
  exact hm.sameOutside_within hwf hw.1

/-- **A leaf's written word**: the value `x` of its symbolic value, at its region's base. -/
theorem write_word (hm : Match env S d) (hw : wrOk S ws = true) {w : Write} (hwm : w ∈ ws)
    {b : BitVec 64} {n : Nat} (hb : env.regions[w.r]? = some (b, n)) (hn : w.off + w.n ≤ n)
    {x : Nat} (hx : (w.v.eval env).toNat = x) (hxn : x < 256 ^ w.n) :
    WordAt d.dmem (b + BitVec.ofNat 64 w.off) w.n x := by
  simp only [wrOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hw
  refine wordAt_of_digits hxn fun i hi ↦ ?_
  have hf := hw.2 w hwm i hi
  have e := hm.mem w.r b n hb (w.off + i) (by omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, e]
  unfold memByte
  rw [hf]
  dsimp only
  rw [Sym.byteOf, hx, Nat.pow_mul]

end

variable [Host] {ρ : RunCfg} {k : Nat} {r : RC}

namespace RC

/-- **RSP at a cut**, RSP the frame's `8`: `R`. -/
theorem cut_rsp {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = rsFS ++ more)
    (hrsp : B.S.reg .rsp = some (.ptr 0 8)) {Q : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : r.At k B Q g st) :
    rspOf st.data = r.c.R := by
  show st.data.regs.get64 .rsp = _
  rw [hA.m.regs .rsp _ hrsp]
  show (B.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
  rw [(base_fs (k := k) hrs).1, hA.p.1.base]
  exact BitVec.sub_add_cancel _ _

/-- `R` and the frame as numbers: `R - 8` from `R.toNat - 8`, the frame not wrapping. -/
theorem frame_bounds (P : r.Pre) :
    8 ≤ r.c.R.toNat ∧ (r.c.R - 8#64).toNat = r.c.R.toNat - 8 ∧ r.c.R.toNat + 2800 ≤ 2 ^ 64 := by
  have hnw : NoWrap (frameReg r.c.R).1 (frameReg r.c.R).2 := P.fr.noWrap
  have h8 : 8 ≤ r.c.R.toNat := by
    have := P.on.rt.1.1
    rw [P.pre.rsp] at this
    omega
  have e8 : (r.c.R - 8#64).toNat = r.c.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  unfold NoWrap frameReg frameRegBytes at hnw
  dsimp only at hnw
  rw [e8] at hnw
  exact ⟨h8, e8, by omega⟩

/-- `R + o` as a number, `o` in the frame. -/
theorem R_add (P : r.Pre) {o : Nat} (ho : o < 2800) :
    (r.c.R + BitVec.ofNat 64 o).toNat = r.c.R.toNat + o := by
  obtain ⟨-, -, hnw⟩ := frame_bounds P
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : o < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]

/-- **A frame range's bytes as numbers**: the `k` bytes from `R + o`. -/
theorem frame_nat (P : r.Pre) {o k : Nat} (hk : 0 < k) (hok : o + k ≤ 2800) {p : BitVec 64}
    (hp : InRange (r.c.R + BitVec.ofNat 64 o) k p) :
    r.c.R.toNat + o ≤ p.toNat ∧ p.toNat < r.c.R.toNat + o + k := by
  obtain ⟨-, -, hnw⟩ := frame_bounds P
  have eo := R_add P (o := o) (by omega)
  have := (ProverX64V3Clmul.Runtime.inRange_iff (by rw [eo]; omega)).1 hp
  rw [eo] at this
  exact this

/-- **A known word of the frame at a cut**, at `off + 8` of region 0: the word at `R + off`. -/
theorem frame_word {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = rsFS ++ more)
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At k B Q g st) {off n : Nat} {v : Sym} (hw : ⟨0, off + 8, n, v⟩ ∈ B.words) {x : Nat}
    (hx : (v.eval (B.envAt k g st.data)).toNat = x) (hxn : x < 256 ^ n) :
    WordAt st.data.dmem (r.c.R + BitVec.ofNat 64 off) n x := by
  refine wordAt_of_digits hxn fun i hi ↦ ?_
  have := hA.m.known ⟨0, off + 8, n, v⟩ hw i hi
  have e : (B.envAt k g st.data).base 0 + BitVec.ofNat 64 (off + 8 + i) =
      r.c.R + BitVec.ofNat 64 off + BitVec.ofNat 64 i := by
    rw [(base_fs (k := k) hrs).1, hA.p.1.base, show off + 8 + i = (off + i) + 8 by omega,
      sub8_add _ _ (by omega), Nat.add_sub_cancel, BitVec.ofNat_add, BitVec.add_assoc]
  rw [e] at this
  refine this.trans ?_
  rw [Sym.byteOf, hx, Nat.pow_mul]

/-- **A frame byte in no dirty range is the piece's entry's**, at a cut over the frame, the
segment and the lookup whose dirty ranges are `dirtyRs`: a byte from `R - 8` below `R + 2800`
off the return slot and the piece's three frame ranges. -/
theorem keep_frame (P : r.Pre) {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = rsFS ++ more)
    (hd : B.dirty = dirtyRs) {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At k B Q g st) {p : BitVec 64}
    (hp1 : r.c.R.toNat ≤ p.toNat + 8) (hp2 : p.toNat < r.c.R.toNat + 2800)
    (hn0 : ¬ p.toNat < r.c.R.toNat) (hn1 : ¬ (r.c.R.toNat + 24 ≤ p.toNat ∧ p.toNat < r.c.R.toNat + 48))
    (hn2 : ¬ (r.c.R.toNat + 64 ≤ p.toNat ∧ p.toNat < r.c.R.toNat + 80))
    (hn3 : ¬ (r.c.R.toNat + 144 ≤ p.toNat ∧ p.toNat < r.c.R.toNat + 176)) :
    st.data.dmem.get? p = r.m.dmem.get? p := by
  obtain ⟨h8, e8, hnw⟩ := frame_bounds P
  have hg := hA.p.1
  have hfr : InRange (r.c.R - 8#64) 2808 p := inRange_nat (by rw [e8]; omega) (by rw [e8]; omega)
  have hi : (p - (r.c.R - 8#64)).toNat < 2808 := hfr
  have hpe : r.c.R - 8#64 + BitVec.ofNat 64 (p - (r.c.R - 8#64)).toNat = p := base_off _ _
  have hout : ¬ r.O p := by
    have h' : ¬ FrameAddress.Out r.ctx
        (r.c.R - 8#64 + BitVec.ofNat 64 (p - (r.c.R - 8#64)).toNat) := out_frame P.hf _ hi
    rwa [hpe] at h'
  have hunm : ¬ Unm r.m p := by
    have hm := P.fr.mapped _ hi
    rw [show (frameReg r.c.R).1 = r.c.R - 8#64 from rfl, hpe] at hm
    exact ProverX64V3Clmul.KeccakGkr.not_isNone_of_isSome hm
  refine hA.frame p fun h ↦ ?_
  rcases h with h | (h | h) | h | h
  · rw [hd] at h
    obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
    rw [regions_gh (k := k) hrs hg] at hb
    simp only [dirtyRs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> dsimp only at hb h1 h2 <;>
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
        Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb <;> try rw [e8] at h1 h2
    · omega
    · omega
    · omega
    · omega
    · -- The segment is apart from the frame.
      have hap : Apart (frameReg r.c.R).1 (frameReg r.c.R).2 r.c.sa segBytes :=
        P.fr.seg _ List.mem_cons_self
      unfold Apart frameReg frameRegBytes segBytes at hap
      dsimp only at hap
      rw [e8] at hap
      omega
  · exact hout h
  · exact hunm h
  · exact hout h
  · exact hunm h

end RC

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Reads
