module

public import ProverAsm.Contract.Bus.TableInputs
public import ProverX64V3Clmul.Field.Powers
import ProverAsm.Bus.X64.LayoutTables.Kit
import ProverAsm.Bus.X64.BalanceCallees.FoldHalves.Values
import ProverAsm.Commit.X64.Mem
import ProverAsm.Runtime.Hole
import ProverAsm.Runtime.Mono
import ProverX64V3Clmul.KeccakGkr.PolyEval.Call
import ProverX64V3Clmul.KeccakGkr.PolyEval.Rt

/-!
# `field::powers` against its contract among `table_inputs`' callees

**`powersSpec`**: rustc's `powers` meets `Contract.Bus.TableInputs.PowersSpec`, `malloc` meeting its own. The run is
`ProverX64V3Clmul.Field.Powers.powers_run`. Here its element is the specification's (`eOf`), its result the
specification's `powers` (`elems_at`), and its effect on the runtime the contract's (`post_of`): the buffer is the one
new live block, and nothing of the hole is mapped.
-/

namespace ProverAsm.Bus.X64.TableInputs

open NativeRustcX64 LeanVM.Parameters ProverAsm.FieldE
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.TableInputs
open ProverX64V3Clmul.Field.Powers (powersFrame F192At)

@[expose] public section

/-- The Rust's `F192` of an `E`. -/
def eOf (x : E) : F192 := ⟨x.c0.lane.toBitVec, x.c1.lane.toBitVec, x.c2.lane.toBitVec⟩

end

public section

theorem toE_eOf (x : E) : (eOf x).toE = x := rfl

/-! ## Elements in memory -/

/-- A word of the `powers` proof as a `usize`. -/
theorem usizeAt_of_wordAt {d : DataMem} {a w : BitVec 64} (h : KeccakF.WordAt d a w) : UsizeAt d a w.toNat :=
  LayoutTables.usizeAt_of_bytes fun i hi ↦ by
    rw [h i (by simpa using hi)]
    simp

/-- A `usize` as a word of the `powers` proof. -/
theorem wordAt_of_usizeAt {d : DataMem} {a w : BitVec 64} (h : UsizeAt d a w.toNat) : KeccakF.WordAt d a w := by
  intro i hi
  have hi8 : i < 8 := by simpa using hi
  rw [LayoutTables.bytes_of_usizeAt h i hi8]
  simp

/-- An element of the `powers` proof as an `E`. -/
theorem esAt_of_f192At {d : DataMem} {a : BitVec 64} {e : F192} (hnw : NoWrap a 24) (h : F192At d a e) :
    EsAt d a [e.toE] :=
  LayoutTables.esAt_of_limbs hnw fun j ↦ match j with
    | 0 => by
      have := usizeAt_of_wordAt h.1
      rwa [show a = a + BitVec.ofNat 64 (8 * (0 : Fin 3).val) from (BitVec.add_zero a).symm] at this
    | 1 => usizeAt_of_wordAt h.2.1
    | 2 => usizeAt_of_wordAt h.2.2

/-- An `E` as an element of the `powers` proof. -/
theorem f192At_of_esAt {d : DataMem} {a : BitVec 64} {x : E} (h : EsAt d a [x]) : F192At d a (eOf x) :=
  ⟨wordAt_of_usizeAt (by
      have := LayoutTables.esAt_limb h 0
      rwa [show a + BitVec.ofNat 64 (8 * (0 : Fin 3).val) = a from BitVec.add_zero a] at this),
    wordAt_of_usizeAt (LayoutTables.esAt_limb h 1), wordAt_of_usizeAt (LayoutTables.esAt_limb h 2)⟩

/-- **A run of `E`s from its elements.** -/
theorem esAt_of_elems {d : DataMem} {a : BitVec 64} {xs : List E} (hnw : NoWrap a (24 * xs.length))
    (h : ∀ (i : Nat) (hi : i < xs.length), EsAt d (a + BitVec.ofNat 64 (24 * i)) [xs[i]]) : EsAt d a xs := by
  refine ⟨hnw, fun i hi ↦ ?_⟩
  have hi' : i < 24 * xs.length := by simpa [LayoutTables.E_toBytes_length, Nat.mul_comm] using hi
  have hb := (h (i / 24) (by omega)).2 (i % 24) (by simp [LayoutTables.E_toBytes_length]; omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at hb
  have e := BalanceCallees.FoldHalves.flatMap_toBytes_getElem xs (i := i / 24) (by omega) (b := i % 24)
    (Nat.mod_lt _ (by decide))
  simp only [Nat.div_add_mod] at e
  rw [hb, e]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- The specification's powers, one at a time. -/
theorem powersFrom_getElem (x : E) : ∀ (n : Nat) (acc : E) (i : Nat)
    (hi : i < (LeanVM.Protocol.Verifier.powersFrom acc x n).length),
    (LeanVM.Protocol.Verifier.powersFrom acc x n)[i] = acc * x ^ i
  | 0, _, _, hi => by simp [LeanVM.Protocol.Verifier.powersFrom] at hi
  | _ + 1, _, 0, _ => by simp [LeanVM.Protocol.Verifier.powersFrom]
  | n + 1, acc, i + 1, _ => by
    simp only [LeanVM.Protocol.Verifier.powersFrom, List.getElem_cons_succ, powersFrom_getElem x n, pow_succ]
    ring

theorem powers_length (x : E) (n : Nat) : (LeanVM.Protocol.Verifier.powers x n).length = n := by
  suffices h : ∀ acc, (LeanVM.Protocol.Verifier.powersFrom acc x n).length = n from h _
  induction n with
  | zero => intro _; rfl
  | succ n ih => intro acc; simp [LeanVM.Protocol.Verifier.powersFrom, ih]

theorem powers_getElem (x : E) (n i : Nat) (hi : i < (LeanVM.Protocol.Verifier.powers x n).length) :
    (LeanVM.Protocol.Verifier.powers x n)[i] = x ^ i := by
  simp only [LeanVM.Protocol.Verifier.powers, powersFrom_getElem, one_mul]

/-! ## The entry -/

variable [Kraken.Labels] {rt : Runtime} {S n : Nat} {σ : RtState} {x : E} {m m' : MachineData}

/-- **The contract's entry state is the proof's.** -/
theorem pre_of (h : PowersPre rt (S + powersFrame) σ x n m) :
    ProverX64V3Clmul.Field.Powers.PowersPre rt S σ (eOf x) m := by
  obtain ⟨hrt, hdf, hal, hmap, hn, hlt, hx, ht, ⟨hR, -⟩, hro, hsep⟩ := h
  obtain ⟨hout, hown, hgot⟩ := hR (reg m .rdi, 24) (List.mem_singleton_self _)
  have area : ∀ (a : BitVec 64) (l : Nat), Mapped m.dmem a l → OffStack m (S + powersFrame) a l →
      (∀ i < l, ¬ σ.own (a + BitVec.ofNat 64 i)) → ProverX64V3Clmul.Field.Powers.Area S σ m a l :=
    fun a l h1 h2 h3 ↦ ⟨h1, h2.1, ProverAsm.Commit.X64.Apart.symm h2.2, h3⟩
  have t1 := ht (".LCPI764_2", [1, 0, 0, 0]) (by simp [powersTables])
  have t2 := ht (".LCPI764_1", reduceNibbles) (by simp [powersTables])
  have ro : ∀ r ∈ (reg m .rsi, 24) :: Statement.tableRegions powersTables,
      OffStack m (S + powersFrame) r.1 r.2 ∧ (∀ i < r.2, ¬ σ.own (r.1 + BitVec.ofNat 64 i)) ∧
        Apart (reg m .rdi) 24 r.1 r.2 :=
    fun r hr ↦ ⟨(hro r hr).1, (hro r hr).2.1,
      ProverAsm.Commit.X64.Apart.symm (hsep r hr (reg m .rdi, 24) (List.mem_singleton_self _))⟩
  have rx := ro (reg m .rsi, 24) (by simp)
  have r1 := ro (addrOf ".LCPI764_2", 4) (by simp [powersTables, Statement.tableRegions, addrOf])
  have r2 := ro (addrOf ".LCPI764_1", 16) (by simp [powersTables, Statement.tableRegions, reduceNibbles, addrOf])
  exact ⟨hrt, hdf, hal, by rw [hn]; exact hlt, area _ _ hmap hout hown, hgot,
    area _ _ (LayoutTables.esAt_mapped hx) rx.1 rx.2.1, f192At_of_esAt hx,
    area _ _ t1.2.1 r1.1 r1.2.1, t1.1.1, area _ _ t2.2.1 r2.1 r2.2.1, t2.1.1, t2.1.2, rx.2.2, r1.2.2, r2.2.2⟩

/-! ## The return -/

/-- The run changed no byte of the hole that was not mapped. -/
theorem holeKept_of (hpre : ProverX64V3Clmul.Field.Powers.PowersPre rt S σ (eOf x) m)
    (h : ProverX64V3Clmul.Field.Powers.PowersPost rt S σ (eOf x) m m') : HoleKept m m' := by
  obtain ⟨-, -, buf, -, -, -, -, hc⟩ := h
  have hfr : ∀ p, InRange (rspOf m - BitVec.ofNat 64 powersFrame) powersFrame p → (m.dmem.get? p).isSome := fun p hp ↦
    ProverX64V3Clmul.KeccakGkr.Mapped.of_inRange hpre.rt.1.2.2
      (ProverX64V3Clmul.KeccakGkr.powersFrame_scratchRet hpre.rt.1 hp)
  have hout : ∀ p, InRange (reg m .rdi) 24 p → (m.dmem.get? p).isSome :=
    fun p hp ↦ ProverX64V3Clmul.KeccakGkr.Mapped.of_inRange hpre.out.1 hp
  rcases hc with ⟨-, -, hso⟩ | ⟨-, hb, m1, m2, σ2, -, -, hso1, hk1, hal, -, hso2⟩
  · exact HoleKept.of_sameOutside hso fun p hp ↦ hp.elim (hfr p) (hout p)
  · obtain ⟨hpost, hh, hhole⟩ := hal
    have hkeep : ∀ p, (m.dmem.get? p).isSome → ¬ σ.own p → (m2.dmem.get? p).isSome := fun p hp ho ↦
      hpost.1.2 p (fun h ↦ h.elim ho id) (hk1 p hp)
    have hbuf : Mapped m2.dmem buf (24 * (reg m .rdx).toNat) := by
      rcases hh with h | h
      · exact absurd h.1 hb
      · exact h.2.1.1
    refine ((HoleKept.of_sameOutside hso1 hfr).trans hhole).trans (HoleKept.of_sameOutside hso2 fun p hp ↦ ?_)
    rcases hp with hp | hp | hp
    · exact hkeep p (hfr p hp) (hpre.rt.2.2.2.1 p (ProverX64V3Clmul.KeccakGkr.powersFrame_scratchRet hpre.rt.1 hp))
    · refine hkeep p (hout p hp) ?_
      obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hp
      exact hpre.out.2.2.2 i hi
    · exact ProverX64V3Clmul.KeccakGkr.Mapped.of_inRange hbuf hp

/-- The buffer's address: not null, 8-aligned. -/
theorem buf_ok (h : ProverX64V3Clmul.Field.Powers.PowersPost rt S σ (eOf x) m m') :
    ∃ buf : BitVec 64, UsizeAt m'.dmem (reg m .rdi + 8#64) buf.toNat ∧ buf ≠ 0 ∧ buf.toNat % 8 = 0 := by
  obtain ⟨-, -, buf, -, h8, -, -, hc⟩ := h
  refine ⟨buf, usizeAt_of_wordAt h8, ?_⟩
  rcases hc with ⟨-, rfl, -⟩ | ⟨hn, hb, m1, m2, σ2, -, -, -, -, hal, -, -⟩
  · decide
  · rcases hal.2.1 with h | h
    · exact absurd h.1 hb
    · exact ⟨hb, h.2.2.1 3 (by decide) (by omega)⟩

/-- **The proof's return is the contract's.** -/
theorem post_of (hpre : PowersPre rt (S + powersFrame) σ x n m)
    (h : ProverX64V3Clmul.Field.Powers.PowersPost rt S σ (eOf x) m m') :
    PowersPost rt (S + powersFrame) σ x n m m' := by
  have hpre' := pre_of hpre
  have hn : (reg m .rdx).toNat = n := hpre.2.2.2.2.1
  have hlt : n < 2 ^ 58 := hpre.2.2.2.2.2.1
  obtain ⟨b, hb8, hb0, hba⟩ := buf_ok h
  obtain ⟨σ', buf, f, h0, h8, h16, hel, hc⟩ := ProverX64V3Clmul.KeccakGkr.powers_frame hpre' h
  obtain rfl : b = buf := BitVec.eq_of_toNat_eq (by
    have e1 := LayoutTables.word_of_usizeAt hb8
    have e2 := LayoutTables.word_of_usizeAt (usizeAt_of_wordAt h8)
    have := e1.symm.trans e2
    simpa using congrArg BitVec.toNat this)
  rw [hn] at hel hc
  obtain ⟨hk, hinv, hla, hso, howns, hgs, hth⟩ := f
  have hlive : σ'.live = bufBlock b (24 * n) ++ σ.live := by
    rcases hc with ⟨h1, -, h2⟩ | ⟨h1, h2, -⟩
    · simp [bufBlock, h1, h2]
    · simp [bufBlock, h2, show 24 * n ≠ 0 by omega]
  have hnw : NoWrap b (24 * n) := by
    rcases hc with ⟨h1, -, -⟩ | ⟨-, h2, -⟩
    · subst h1
      have := b.isLt
      unfold NoWrap
      omega
    · exact (hla.2.2 (b, 24 * n) (h2 ▸ List.mem_cons_self)).2.1
  have hrt : RtPost rt (S + powersFrame) σ σ' (InRange (reg m .rdi) 24) m m' := by
    refine ⟨⟨h.1.regs, hk⟩, hinv, hla, fun p hp ↦ hso p fun h' ↦ hp ?_,
      fun p hp ↦ (howns p hp).imp_right fun h ↦ .inl (h.elim id False.elim), hgs, hth⟩
    rcases h' with h' | (h' | h' | h' | h') | h' | h'
    · exact .inl h'
    · exact .inr (.inl h')
    · exact .inr (.inr (.inl h'))
    · exact .inl h'
    · exact .inr (.inr (.inr h'))
    · exact h'.elim
    · exact .inr (.inr (.inr h'))
  refine ⟨σ', b, hrt, fun p hp ↦ (howns p hp).imp_right fun h ↦ h.elim id False.elim, holeKept_of hpre' h, h.2.1,
    ⟨⟨n, hn ▸ usizeAt_of_wordAt h0, usizeAt_of_wordAt h8, ?_, ?_, by omega, hb0, hba⟩,
      esAt_of_elems (by rw [powers_length]; exact hnw) fun i hi ↦ ?_⟩, hn ▸ usizeAt_of_wordAt h0, hlive, ?_⟩
  · rw [powers_length, ← hn]
    exact usizeAt_of_wordAt h16
  · rw [powers_length]
  · have hin : i < n := by rwa [powers_length] at hi
    obtain ⟨e, he, hv⟩ := hel i hin
    rw [powers_getElem]
    rw [toE_eOf] at hv
    rw [← hv]
    refine esAt_of_f192At ?_ he
    unfold NoWrap at hnw ⊢
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 24 * i < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  · rcases hc with ⟨h1, -, -⟩ | ⟨h1, h2, h3⟩
    · exact .inl h1
    · have hmem : (b, 24 * n) ∈ σ'.live := h2 ▸ List.mem_cons_self
      refine .inr ⟨⟨(hla.2.2 _ hmem).1, (hla.2.2 _ hmem).2.1, fun i hi ↦ ⟨(h3 i hi).imp_right .inl, hla.1 _ hmem i hi,
        fun hs ↦ not_scratchRet_of_fresh hpre.1 (h3 i hi) hs⟩⟩, hmem, fun hin ↦ ?_⟩
      have hd := hla.2.1
      unfold LiveDisjoint at hd
      rw [h2, List.pairwise_cons] at hd
      have := hd.1 _ hin
      unfold Apart at this
      omega

omit [Kraken.Labels] in
/-- **`powers` meets its contract**, `malloc` meeting its own. -/
theorem powersSpec [Host] {k S0 : Nat} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Field.FieldPowers.code k)
    (hmal : MallocSpec rt S0) (hS : S0 + powersFrame ≤ S) : PowersSpec rt S := by
  obtain ⟨T, rfl⟩ : ∃ T, S = T + powersFrame := ⟨S - powersFrame, by omega⟩
  exact fun σ x n m h ↦ (ProverX64V3Clmul.Field.Powers.powers_run hp (hmal.up (by omega)) σ (eOf x) m
    (pre_of h)).mono fun _ hq ↦
    hq.imp (fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, post_of h h3⟩) fun h ↦ ⟨h.atStop, h⟩

end

#guard_axioms powersSpec

end ProverAsm.Bus.X64.TableInputs
