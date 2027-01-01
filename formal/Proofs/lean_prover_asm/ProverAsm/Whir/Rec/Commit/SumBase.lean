module

public import ProverAsm.Whir.Rec.Commit.Root5
public import ProverAsm.Whir.X64.RecDrain.Contract
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# A level's next commitment: a slot and its words

- `SlotAt`: an `Option` of a scalar by its tag and its words; `slotAt_of` reads it from `OptEAt`.
- `optSum`: the sum of the first slots.
- `ew`: a scalar's word; `ew_add`: the sum by `xor`.
- `walk1`, `leaf1`: a walk that reads one range apart from the frame.
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Statement.Whir.X64
open ProverAsm.Whir.X64.RecDrain (OptEAt slotAddr)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol

set_option linter.unusedSectionVars false

@[expose] public section

/-- Word `j` of a scalar, as a register holds it. -/
def ew (y : E) (j : Nat) : BitVec 64 := BitVec.ofNat 64 (eWord y j)

/-- The sum of the first `n` slots; an empty slot counts zero. -/
def optSum (vs : Nat → Option E) : Nat → E
  | 0 => 0
  | n + 1 => optSum vs n + (vs n).getD 0

/-- **A slot by its tag and its words.** -/
structure SlotAt (d : DataMem) (q : BitVec 64) (v : Option E) (t w0 w1 w2 : BitVec 64) : Prop where
  tag : WordAt d q 8 t.toNat
  h0 : WordAt d (off q 8) 8 w0.toNat
  h1 : WordAt d (off q 16) 8 w1.toNat
  h2 : WordAt d (off q 24) 8 w2.toNat
  val : (v = none ∧ t = 0#64) ∨ ∃ x, v = some x ∧ t = 1#64 ∧ w0 = ew x 0 ∧ w1 = ew x 1 ∧ w2 = ew x 2

end

public section

theorem ew_add (x y : E) (j : Nat) : ew (x + y) j = ew x j ^^^ ew y j := by
  unfold ew eWord ProverAsm.Statement.limbWords
  rcases j with _ | _ | _ | j
  · show BitVec.ofNat 64 (x + y).c0.lane.toNat = BitVec.ofNat 64 x.c0.lane.toNat ^^^ BitVec.ofNat 64 y.c0.lane.toNat
    rw [← BitVec.ofNat_xor, ← UInt64.toNat_xor]
    rfl
  · show BitVec.ofNat 64 (x + y).c1.lane.toNat = BitVec.ofNat 64 x.c1.lane.toNat ^^^ BitVec.ofNat 64 y.c1.lane.toNat
    rw [← BitVec.ofNat_xor, ← UInt64.toNat_xor]
    rfl
  · show BitVec.ofNat 64 (x + y).c2.lane.toNat = BitVec.ofNat 64 x.c2.lane.toNat ^^^ BitVec.ofNat 64 y.c2.lane.toNat
    rw [← BitVec.ofNat_xor, ← UInt64.toNat_xor]
    rfl
  · simp

theorem ew_zero (j : Nat) : ew 0 j = 0#64 := by
  rcases j with _ | _ | _ | j <;> rfl

theorem xor64 (x y : BitVec 64) : BinOp.apply .xor .W64 x y = x ^^^ y := by
  simp only [BinOp.apply, low_W64, ext_W64]

theorem ew_lit (y : E) (j : Nat) : BitVec.ofNat 64 (eWord y j) = ew y j := rfl

/-- **The code's count of pairs, twice.** -/
theorem pairs_nat {n : Nat} (h0 : 0 < n) (hn : n < 2 ^ 57) :
    BinOp.apply .and .W64 (BinOp.apply .add .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 (128 * (n - 1))) (BitVec.ofNat 64 7)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 288230376151711742) = BitVec.ofNat 64 (2 * (n / 2)) := by
  have h7 : shiftCount .W64 (BitVec.ofNat 64 7) = 7 := by decide
  have e1 : BinOp.apply .shr .W64 (BitVec.ofNat 64 (128 * (n - 1))) (BitVec.ofNat 64 7) = BitVec.ofNat 64 (n - 1) := by
    simp only [BinOp.apply, low_W64, ext_W64, h7]
    apply BitVec.eq_of_toNat_eq
    show (BitVec.ofNat 64 (128 * (n - 1)) >>> 7).toNat = _
    rw [BitVec.toNat_ushiftRight, nat64 (by omega), nat64 (by omega), Nat.shiftRight_eq_div_pow]
    omega
  rw [e1, ProverAsm.Commit.X64.Keep.add_nat, Nat.sub_add_cancel h0]
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, nat64 (by omega), nat64 (by omega), nat64 (by omega)]
  have d : (n &&& 288230376151711742) / 2 = n / 2 := by
    rw [Nat.and_div_two, show 288230376151711742 / 2 = 2 ^ 57 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  have m : (n &&& 288230376151711742) % 2 = 0 := by
    rw [show (2 : Nat) = 2 ^ 1 from rfl, Nat.and_mod_two_pow, show 288230376151711742 % 2 ^ 1 = 0 from rfl, Nat.and_zero]
  omega

/-- **The code's parity test**: bit `7` of `128 · (n − 1)`. -/
theorem parity (n : Nat) : (low .W8 (BinOp.apply .and .W8 (BitVec.ofNat 64 (128 * n)) (BitVec.ofNat 64 (128 * n)))).msb = decide (n % 2 = 1) := by
  have e : low .W8 (BitVec.ofNat 64 (128 * n)) = low .W8 (BitVec.ofNat 64 (128 * (n % 2))) := by
    apply BitVec.eq_of_toNat_eq
    show (BitVec.setWidth 8 (BitVec.ofNat 64 (128 * n))).toNat = (BitVec.setWidth 8 (BitVec.ofNat 64 (128 * (n % 2)))).toNat
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  simp only [BinOp.apply, e]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] <;> decide

theorem tag_none : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (Sym.bytesOf 0#64 0 1) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = true := by decide

theorem tag_some : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (Sym.bytesOf 1#64 0 1) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = false := by decide

theorem slotAt_of {d : DataMem} {q : BitVec 64} {v : Option E} (h : OptEAt d q v) (hm : Mapped d q 32) : ∃ t w0 w1 w2, SlotAt d q v t w0 w1 w2 := by
  have wd : ∀ o, o + 8 ≤ 32 → ∃ w : BitVec 64, WordAt d (off q o) 8 w.toNat := fun o ho ↦ by
    have hs : Mapped d (off q o) 8 := fun i hi ↦ by
      unfold off
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hm (o + i) (by omega)
    exact ⟨BitVec.ofNat 64 (wordOf d (off q o) 8), word_self hs⟩
  cases v with
  | none =>
    obtain ⟨w0, h0⟩ := wd 8 (by decide)
    obtain ⟨w1, h1⟩ := wd 16 (by decide)
    obtain ⟨w2, h2⟩ := wd 24 (by decide)
    exact ⟨0#64, w0, w1, w2, h, h0, h1, h2, .inl ⟨rfl, rfl⟩⟩
  | some x =>
    obtain ⟨h1, h2⟩ := h
    obtain ⟨e0, e1, e2⟩ := eAt_words h2
    have r : ∀ j, (ew x j).toNat = eWord x j := fun j ↦ nat64 (by
      unfold eWord ProverAsm.Statement.limbWords
      rcases j with _ | _ | _ | j
      · exact x.c0.lane.toNat_lt
      · exact x.c1.lane.toNat_lt
      · exact x.c2.lane.toNat_lt
      · exact Nat.two_pow_pos _)
    refine ⟨1#64, ew x 0, ew x 1, ew x 2, h1, ?_, ?_, ?_, .inr ⟨x, rfl, rfl, rfl, rfl, rfl⟩⟩
    · rw [r]; exact e0
    · rw [r]
      have := e1
      rwa [show q + 8#64 + 8#64 = off q 16 by unfold off; rw [BitVec.add_assoc]; rfl] at this
    · rw [r]
      have := e2
      rwa [show q + 8#64 + 16#64 = off q 24 by unfold off; rw [BitVec.add_assoc]; rfl] at this

/-- **A slot where the block's bytes are the same.** -/
theorem SlotAt.keep {d d' : DataMem} {q : BitVec 64} {v : Option E} {t w0 w1 w2 : BitVec 64} (h : SlotAt d q v t w0 w1 w2) (hs : Eqs d d' q 32) : SlotAt d' q v t w0 w1 w2 := by
  refine ⟨(hs.mono (by decide)).wordAt h.tag, (hs.sub (by decide)).wordAt h.h0, (hs.sub (by decide)).wordAt h.h1, (hs.sub (by decide)).wordAt h.h2, h.val⟩

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {own : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {k : Nat} {st s0 st' : MachineState} {A : Cut2} {g : Nat → BitVec 64} {q : BitVec 64} {n : Nat}

theorem reads1 (hrs : A.rs = [(17, recFrame + 16 + 8), (30, n)]) (h17 : g 17 = rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) (h30 : g 30 = q) (hro : ReadOk S 8 m0 st.data.dmem (q, n)) :
    Reads A recFrame 8 S m0 st.data.dmem g [(q, n)] := by
  refine ⟨?_, fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; exact hro, List.pairwise_singleton _ _, by decide⟩
  show A.rs.map (fun r ↦ (g r.1, r.2)) = _
  simp only [hrs, List.map_cons, List.map_nil, h17, h30]

theorem base1 (hA : Reads A recFrame 8 S m0 st.data.dmem g [(q, n)]) : (A.envAt k g st.data).base 1 = q := by
  show (((A.regions g)[1]?).map (·.1)).getD 0 = _
  rw [hA.rs]
  rfl

theorem eval1 (hA : Reads A recFrame 8 S m0 st.data.dmem g [(q, n)]) (o : Nat) : (Sym.ptr 1 (o : Int)).eval (A.envAt k g st.data) = off q o := by
  show (A.envAt k g st.data).base 1 + BitVec.ofInt 64 (o : Int) = _
  rw [base1 hA, BitVec.ofInt_natCast]

/-- **A walk that reads one range apart from the frame.** -/
theorem walk1 (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hS : recFrame + 8 ≤ S) (hp : Placed recCode k)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines' own st.data) {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} (hw : run recCode jt cuts A.i A.S = some lv)
    (hA : Reads A recFrame 8 S m0 st.data.dmem g [(q, n)]) (hal : A.aliases = []) (hla : A.labels = []) (hvr : A.vregs = []) (hbd : A.bounds = [])
    (hpc : st.pc = Host.addrOf (k + A.i)) (hregs : ∀ p ∈ A.regs, p = (.rsp, .ptr 0 8) ∨ (p.2 = .ptr 1 0 ∧ reg st.data p.1 = q) ∨ reg st.data p.1 = p.2.eval (A.envAt k g st.data))
    (hwords : ∀ w ∈ A.words, (w.r = 0 ∧ w.n = 8 ∧ 8 ≤ w.off ∧ FrWord m0 (w.off - 8) (w.v.eval (A.envAt k g st.data)).toNat st.data) ∨
      (w.r = 1 ∧ w.n ≤ 8 ∧ WordAt st.data.dmem (off q w.off) 8 (w.v.eval (A.envAt k g st.data)).toNat))
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv) (hr : Reaches s0 st) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k g st.data) k st' → Reaches s0 st' → Eventually (step1 Host.exe) R st') lv) : Eventually (step1 Host.exe) R st := by
  refine ro_walk H hAr hA hk hS hp hw hpc (fun p hp' ↦ ?_) (fun w hw h0 ↦ ?_) (fun w hw h0 i hi ↦ ?_) (fun p hp ↦ ?_) (fun p hp ↦ ?_) hvr hbd hret hr cont
  · rcases hregs p hp' with rfl | ⟨h1, h2⟩ | h
    · rw [show (Sym.ptr 0 8) = Sym.ptr 0 ((0 + 8 : Nat) : Int) from rfl, hA.eval_ptr (k := k) 0]
      exact hk.rsp.trans (by unfold slot; simp)
    · rw [h1, show (Sym.ptr 1 0) = Sym.ptr 1 ((0 : Nat) : Int) from rfl, eval1 hA 0, h2]
      exact (BitVec.add_zero q).symm
    · exact h
  · rcases hwords w hw with h | h
    · exact h.2
    · rw [h.1] at h0
      exact absurd h0 (by decide)
  · rcases hwords w hw with h | ⟨h1, h2, h3⟩
    · exact absurd h.1 h0
    · have := known_word h3 (i := i) (by omega)
      unfold off at this
      rw [h1, base1 hA, BitVec.ofNat_add, ← BitVec.add_assoc]
      exact this
  · rw [hla] at hp
    exact absurd hp List.not_mem_nil
  · rw [hal] at hp
    exact absurd hp List.not_mem_nil

/-- **A leaf of a walk.** -/
theorem leafR (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hS : recFrame + 8 ≤ S)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines' own st.data) {ro : List (BitVec 64 × Nat)} (hA : Reads A recFrame 8 S m0 st.data.dmem g ro) {lf : Leaf}
    (hl : lf.Holds (A.envAt k g st.data) k st') {f' o : Nat} (hsp : lf.S.reg .rsp = some (.ptr 0 (o : Int))) (ho : o + f' = recFrame + 8) {lim : List (Nat × Nat × Nat)} (hw : writesWithin lf.S lim = true)
    (hlim : frameLim recFrame lim = true) :
    Mid rt S σ T pool wp tb cell sc blocks ps m0 st.data.dmem own f' σ' lines' own (frOf lim) st'.data ∧
      (∀ r {v : Sym}, lf.S.reg r = some v → reg st'.data r = v.eval (A.envAt k g st.data)) ∧ ∀ r {o : Nat}, lf.S.reg r = some (.ptr 0 ((o + 8 : Nat) : Int)) → reg st'.data r = fr m0 o :=
  ⟨(Mid.start hk).leaf H hAr hS hA hl hsp ho hw hlim, fun r v h ↦ hl.1.regs r v h, fun r o h ↦ (hl.1.regs r _ h).trans (hA.eval_ptr (k := k) o)⟩

end

end

end ProverAsm.Whir.Rec.Commit
