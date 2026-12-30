module

public import ProverAsm.Layout.FillJob.Keccak.RowOpen
public import ProverAsm.Layout.FillJob.Keccak.RowLook

/-!
# `KECCAK`'s rows: from the bound checks to the first lookup

- `flagN_eval`, `flagS_eval`: the word that the code makes of an instruction's flags is `keccakFlagWord`.
- `rowIn_of`: a row past its bound checks whose instruction is a `KECCAK` has `RowIn`'s facts.
- `step_rO`: from `rO` to a panic or a cut of lookup 0. An instruction that is no `KECCAK` panics.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Layout.FillJob.Block
open ProverAsm.Contract.Layout.FillJobKeccak (code frameSize)
open ProverAsm.Model.Witness.Tables (Op keccakOp)
open LeanVM.Semantics (KeccakFlags)
open LeanVM.Parameters (K)

public section

/-! ## The flag word -/

section
variable [Kraken.Labels] {env : Env}

/-- A byte, loaded. -/
theorem load_byte {r o : Nat} {b : UInt8} (h : env.mem0.get? (env.base r + BitVec.ofNat 64 o) = some b) :
    (Sym.load r o 1).eval env = BitVec.ofNat 64 b.toNat :=
  ProverAsm.Commit.X64.LeafHash.load_of_wordAt (by decide) (wordAt_of_digits (UInt8.toNat_lt b) fun i hi => by
    obtain rfl := Nat.lt_one_iff.mp hi
    rw [BitVec.add_zero, h, Nat.pow_zero, Nat.div_one, UInt8.ofNat_toNat])

/-- The five flags' word with its lowest bits `x`. -/
def flagW (b2 b3 b4 b5 : Bool) (x : BitVec 64) : BitVec 64 :=
  let z := fun b : Bool => UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 (boolByte b).toNat)
  BinOp.apply .or .W64 (BinOp.apply .or .W64 (BinOp.apply .shl .W32 (z b5) (BitVec.ofNat 64 4))
    (BinOp.apply .shl .W32 (z b4) (BitVec.ofNat 64 3))) (BinOp.apply .or .W64 (BinOp.apply .shl .W32 (z b3)
      (BitVec.ofNat 64 2)) (BinOp.apply .or .W64 (BinOp.apply .add .W32 (z b2) (z b2)) x))

/-- `keccakFlagWord` of the flags' fields. -/
def flagV (b1 b2 b3 b4 b5 : Bool) (p : Option (Fin 8)) : K :=
  K.ofBits (b1.toNat + 2 * b2.toNat + 4 * b3.toNat + 8 * b4.toNat + 16 * b5.toNat +
    (p.map fun c ↦ 2 ^ (5 + c.val)).getD 0)

omit [Kraken.Labels] in
theorem flagN_all : ∀ b1 b2 b3 b4 b5 : Bool,
    flagW b2 b3 b4 b5 (UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 (boolByte b1).toNat)) =
      kWord (flagV b1 b2 b3 b4 b5 none) := by decide +kernel

/-- The checks of the flag word (`flagBad`), of its value. -/
def flagBadW (w : BitVec 64) : List Bool :=
  [CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 w) (BitVec.ofNat 64 10)) (BitVec.ofNat 64 2),
    CmpOp.apply .eq .W32 (BinOp.apply .and .W32 w (BitVec.ofNat 64 5)) (BitVec.ofNat 64 5),
    (!CmpOp.apply .ult .W64 w (BitVec.ofNat 64 8191)) && !CmpOp.apply .eq .W64 w (BitVec.ofNat 64 8191),
    !CmpOp.apply .eq .W32 (BinOp.apply .add .W32 (BinOp.apply .add .W32
      (UnOp.apply .popcnt .W64 (BinOp.apply .shr .W64 w (BitVec.ofNat 64 5)))
      (BinOp.apply .and .W32 (BinOp.apply .shr .W32 (UnOp.apply .trunc .W32 w) (BitVec.ofNat 64 3))
          (BitVec.ofNat 64 1)))
        (if CmpOp.apply .bit .W32 w (BitVec.ofNat 64 4) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
          (BitVec.ofNat 64 1)]

theorem flagBad_eval {E : Env} (f : Sym) : (flagBad f).map (·.eval E) = flagBadW (f.eval E) := by
  simp only [flagBad, flagBad.gtE, List.map_cons, List.map_nil, SBool.eval, Sym.eval, flagBadW]
  rfl

/-- The place's number from its byte. -/
def placeW (c : Fin 8) : BitVec 64 :=
  BinOp.apply .shr .W32 (UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 (UInt8.ofNat (2 * c.val)).toNat))
    (BitVec.ofNat 64 1)

omit [Kraken.Labels] in
theorem flagS_all : ∀ (b1 b2 b3 b4 b5 : Bool) (c : Fin 8),
    flagW b2 b3 b4 b5 (BinOp.apply .or .W64 (UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 (boolByte b1).toNat))
      (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BinOp.apply .merge .W8 (placeW c)
        (BinOp.apply .add .W8 (BitVec.ofNat 64 5) (placeW c))))) =
      kWord (flagV b1 b2 b3 b4 b5 (some c)) := by decide +kernel

/-- The word of an instruction's flags with its lowest bits' value `x`. -/
theorem flagE_eval {b2 b3 b4 b5 : Bool} {x : Sym} {v : BitVec 64} (hx : x.eval env = v)
    (h2 : (Sym.load 24 2 1).eval env = BitVec.ofNat 64 (boolByte b2).toNat)
    (h3 : (Sym.load 24 3 1).eval env = BitVec.ofNat 64 (boolByte b3).toNat)
    (h4 : (Sym.load 24 4 1).eval env = BitVec.ofNat 64 (boolByte b4).toNat)
    (h5 : (Sym.load 24 5 1).eval env = BitVec.ofNat 64 (boolByte b5).toNat) :
    (flagE x).eval env = flagW b2 b3 b4 b5 v := by
  subst hx
  unfold flagW
  dsimp only
  rw [← h2, ← h3, ← h4, ← h5]
  rfl

end

/-! ## The row's facts -/

theorem toNat_ofNat32 {n : Nat} (h : n < 2 ^ 32) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- **A row past its bound checks whose instruction is a `KECCAK`** has the facts of the cuts past the head. -/
theorem rowIn_of [Kraken.Labels] {J : Job} {j : Nat} {g : Nat → BitVec 64} {m : MachineData} (h : RowO J j g m)
    (hop : OpAt J.m0.dmem (g 27) (J.a.prog.getD (J.kr j).pc default))
    (hrd : ∀ i < 48, RdB J (g 27 + BitVec.ofNat 64 i)) {mm : Fin 4 → Nat} {tail b8 cap out : Nat} {x : Fin 2 → Nat}
    {f : KeccakFlags} (hk : J.a.prog.getD (J.kr j).pc default = .keccak mm tail b8 cap out x f) : RowIn J j g m := by
  have hR := h.adr
  obtain ⟨p1, p2, r1, r2, w1, w2, w3, w4⟩ := hR.row
  have u32 : ∀ {a : BitVec 64} {n : Nat}, WordAt J.m0.dmem a 4 n → n < 2 ^ 32 := fun hw => by
    rw [← hw.2]
    exact Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ 4) (by decide)
  rw [hk] at hop
  obtain ⟨-, -, -, -, o1, o2, o3, o4, o5, o6⟩ := hop
  have hkop : (J.kop j).1 = [mm 0, mm 1, mm 2, mm 3, tail, b8, cap, out, x 0, x 1] := by
    unfold Job.kop
    rw [hk]
    rfl
  -- the offsets
  have hof : ∀ i < 10, WordAt J.m0.dmem (g 27 + BitVec.ofNat 64 (8 + 4 * i)) 4 ((J.kop j).1.getD i 0) := fun i hi => by
    rw [hkop]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [o1 0, o1 1, o1 2, o1 3, o2, o3, o4, o5, o6 0, o6 1]
  have hlt : ∀ i, J.ix j i < 2 ^ 32 := fun i => by
    unfold Job.ix
    split
    · exact u32 w2
    split
    · exact u32 w3
    split
    · by_cases hi : i - 2 < 10
      · exact u32 (hof _ hi)
      · omega
    split
    · exact u32 w4
    by_cases hi : i - 13 < 30
    · exact u32 (r2 _ hi)
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]
      decide
  -- a word of the row, and one of its instruction
  have rw3 : ∀ {o n v : Nat} {V : Val}, WordAt J.m0.dmem (off (g 26) o) n v → o + n ≤ 172 → (J.val j V).toNat = v →
      WordAt J.m0.dmem (g 26 + BitVec.ofNat 64 o) n (J.val j V).toNat ∧
        ∀ u < n, Fr J (g 26 + BitVec.ofNat 64 o + BitVec.ofNat 64 u) := fun {o n v V} hw ho hv =>
    ⟨hv ▸ hw, fun u hu => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact (hR.rd.2.2 _ (by omega)).1⟩
  have vix : ∀ i, (J.val j (.ix i)).toNat = J.ix j i := fun i => toNat_ofNat32 (hlt i)
  have h10 : (J.kop j).1.length = 10 := by unfold Job.kop; rw [hk]; rfl
  refine ⟨h.toRowB, fun p hp => ?_, fun p hp u hu => ?_, hlt, h10, hR.row.2.2.1⟩
  · simp only [statL, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range] at hp
    rcases hp with (((rfl | rfl | rfl | rfl) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
    · exact rw3 w2 (by decide) (vix 0)
    · exact rw3 w3 (by decide) (vix 1)
    · exact rw3 w4 (by decide) (vix 12)
    · exact rw3 w1 (by decide) rfl
    · refine ⟨?_, fun u hu => ?_⟩
      · have e : (J.val j (.ix (i + 2))).toNat = (J.kop j).1.getD i 0 := by
          rw [vix, Job.ix, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel]
        show WordAt J.m0.dmem (g 27 + BitVec.ofNat 64 (8 + 4 * i)) 4 (J.val j (.ix (i + 2))).toNat
        rw [e]
        exact hof i hi
      · have hu : u < 4 := hu
        show Fr J (g 27 + BitVec.ofNat 64 (8 + 4 * i) + BitVec.ofNat 64 u)
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact (hrd _ (by omega)).1
    · exact rw3 (V := .placed i) (p2 i hi) (by show 8 * i + 8 ≤ 172; omega) rfl
    · refine rw3 (V := .ix (13 + i)) (r2 i hi) (by show 32 + 4 * i + 4 ≤ 172; omega) ?_
      rw [vix, Job.ix, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), Nat.add_sub_cancel_left]
  · simp only [aliL, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · show Fr J (g 24 + BitVec.ofNat 64 8 + BitVec.ofNat 64 u)
      have hu : u < 8 := hu
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (hR.rd.1 _ (by omega)).1
    · show Fr J (g 25 + BitVec.ofNat 64 8 + BitVec.ofNat 64 u)
      have hu : u < 8 := hu
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (hR.rd.2.1 _ (by omega)).1
    · show Fr J (g 26 + BitVec.ofNat 64 160 + BitVec.ofNat 64 u)
      have hu : u < 4 := hu
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (hR.rd.2.2 _ (by omega)).1

/-! ## The step -/

section
variable [Host] {k : Nat} {J : Job}

omit [Host] in
/-- A placed write's byte passes the code's check. -/
theorem placeBad_all : ∀ c : Fin 8, (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (UnOp.apply (.zext .W8) .W32
    (BitVec.ofNat 64 (UInt8.ofNat (2 * c.val)).toNat)) (BitVec.ofNat 64 18446744073709551601))
      (BitVec.ofNat 64 0)) = false := by decide +kernel

omit [Host] in
/-- **A valid `KECCAK`'s flag word passes the code's checks.** -/
theorem flagBad_all : ∀ (b1 b2 b3 b4 b5 : Bool) (p : Option (Fin 8)),
    (LeanVM.Semantics.KeccakFlagBits.mk b1 b2 b3 b4 b5 p).valid = true →
      (flagBadW (kWord (flagV b1 b2 b3 b4 b5 p))).all (!·) = true := by decide +kernel

/-- **From the bound checks to the first lookup**, or a panic. -/
theorem step_rO (hJ : Start J) (hp : Placed code k) {Stp : MachineState → Prop} (hst : StopsTo J Stp) {j : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k J.m0 8 J.Out H0 rO (RowO J j) g st) :
    Eventually (J.tr shape) (fun st' => Stp st' ∨ ∃ g', g' 50 = g 50 ∧ AtNx J k (hN 0) noF g' st') st := by
  have hO := hA.p
  have hcA : RCut rO := by decide +kernel
  obtain ⟨-, -, hopA⟩ := op_addr hJ
  obtain ⟨-, hrd, hop⟩ := hopA _ hO.pc
  have hrd : ∀ i < 48, RdB J (g 27 + BitVec.ofNat 64 i) := fun i hi => by rw [hO.op_eq]; exact hrd i hi
  have hop : OpAt J.m0.dmem (g 27) (J.a.prog.getD (J.kr j).pc default) := by rw [hO.op_eq]; exact hop
  obtain ⟨lv, hw, hchk⟩ := hd_O
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨hnk, hcN⟩, hcS⟩ := hchk
  have b24 : (rO.envAt k g st.data).base 24 = g 27 := by
    rw [base_of (v := 27) (n := 48) rfl]
  -- a byte of the instruction at the cut
  have opb : ∀ {o : Nat} {b : UInt8}, o < 48 → J.m0.dmem.get? (g 27 + BitVec.ofNat 64 o) = some b →
      (Sym.load 24 o 1).eval (rO.envAt k g st.data) = BitVec.ofNat 64 b.toNat := fun {o b} ho hb =>
    load_byte (by
      rw [b24]
      exact (reads_same hJ.pre hJ.s8 hcA.k hA (hrd o ho).1).trans hb)
  have once : onceS.eval (rO.envAt k g st.data) = false :=
    once_cut hJ.pre hJ.s8 hcA.k (hO.com.2.2 22 (by decide)) hO.com.com
  have hret : AllOf (fun lf => lf.stop.RetOk (rO.envAt k g st.data) k) lv := allOf_of_forall fun l hl => by
    have h := List.all_eq_true.mp hnk l hl
    unfold nkLeaf at h
    split at h
    · rename_i r hr
      simp only [Bool.and_eq_true, Nat.beq_eq] at h
      rw [hr, ← h.2]
      rfl
    · rename_i n hr
      rw [hr]
      trivial
    · cases h
  by_cases hkk : ∃ mm tail b8 cap out x f, J.a.prog.getD (J.kr j).pc default = .keccak mm tail b8 cap out x f
  · obtain ⟨mm, tail, b8, cap, out, x, f, hk⟩ := hkk
    have hR := rowIn_of hO hop hrd hk
    have hkf : (J.kop j).2 = f := by unfold Job.kop; rw [hk]; rfl
    rw [hk] at hop
    obtain ⟨-, -, hop0, ⟨hfb, hpl⟩, -⟩ := hop
    have fb : ∀ i (hi : i < 5) b, [boolByte f.odd, boolByte f.outOdd, boolByte f.val, boolByte f.state,
        boolByte f.two][i]? = some b → J.m0.dmem.get? (g 27 + BitVec.ofNat 64 (1 + i)) = some b := fun i hi b hb => by
      have h := hfb i (by simpa using hi)
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add] at h
      rw [h, ← hb]
      exact (List.getElem?_eq_getElem _).symm
    have e1 := opb (by decide) (fb 0 (by decide) _ rfl)
    have e2 := opb (by decide) (fb 1 (by decide) _ rfl)
    have e3 := opb (by decide) (fb 2 (by decide) _ rfl)
    have e4 := opb (by decide) (fb 3 (by decide) _ rfl)
    have e5 := opb (by decide) (fb 4 (by decide) _ rfl)
    have hA' : At2 k J.m0 8 J.Out H0 rO (LkAt J 0 openT noF .N) g st :=
      { hA with p := ⟨j, hR, fun p hp => by
          obtain rfl := List.mem_singleton.mp hp
          exact hO.pcg, trivial, trivial⟩ }
    -- the step, on the leaves none of whose tests is in `bad`
    have go : ∀ {fl : Sym} {bad : List (SBool × Bool)}, openChk fl bad lv = true →
        (∀ c ∈ bad, c.1.eval (rO.envAt k g st.data) = !c.2) → fl.eval (rO.envAt k g st.data) = J.val j .flag →
        Eventually (J.tr shape) (fun st' => Stp st' ∨ ∃ g', g' 50 = g 50 ∧ AtNx J k (hN 0) noF g' st') st :=
      fun {fl bad} hc hv hf => (look_step hJ hA' (.inr (.inl rfl))
        (rx := [(fl, .flag)]) hc
        (fun j' hR' _ p hp => by
          obtain rfl := List.mem_singleton.mp hp
          have hjj : j' = j := by
            have h := hR'.row.symm.trans hR.row
            have h1 := hR'.lt32
            have h2 := hR.lt32
            have h := congrArg BitVec.toNat h
            rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
          rw [hjj]
          exact hf)
        (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) fun _ _ cont =>
          walkK hp hJ hcA.k hA hw hret (allOf_of_forall fun l hl st' hH => by
            by_cases hcc : (bad.any fun c => l.conds.contains c) = true
            · obtain ⟨c, hcb, hcc⟩ := List.any_eq_true.mp hcc
              have h := mem_of_allOf hH.2.1 (List.contains_iff_mem.mp hcc)
              have h : c.1.eval (rO.envAt k g st.data) = c.2 := h
              rw [hv c hcb] at h
              cases hc2 : c.2 <;> rw [hc2] at h <;> cases h
            · exact mem_of_allOf cont (List.mem_filter.mpr ⟨hl, by simp only [hcc, Bool.not_false]⟩) st' hH)).monoR
        fun _ h => .inr h
    have hval : J.val j .flag = kWord (flagV f.odd f.outOdd f.val f.state f.two f.place) := by
      show kWord (LeanVM.Arithmetization.keccakFlagWord (J.kop j).2) = _
      rw [hkf]
      rfl
    -- the checks a valid `KECCAK` passes
    have htg : tagC.eval (rO.envAt k g st.data) = false := by
      have h := opb (o := 0) (b := 5) (by decide) (hop0 0 (by decide))
      show (!CmpOp.apply .eq .W8 ((Sym.load 24 0 1).eval (rO.envAt k g st.data)) (BitVec.ofNat 64 5)) = false
      rw [h]
      decide
    have hfb : ∀ {fl : Sym}, fl.eval (rO.envAt k g st.data) = J.val j .flag → ∀ c ∈ flagBad fl,
        c.eval (rO.envAt k g st.data) = false := fun {fl} hf c hc => by
      have h := List.all_eq_true.mp (flagBad_all f.odd f.outOdd f.val f.state f.two f.place f.valid)
        (c.eval (rO.envAt k g st.data)) (by
          rw [← hval, ← hf, ← flagBad_eval]
          exact List.mem_map_of_mem hc)
      simpa using h
    cases hplc : f.place with
    | none =>
      rw [hplc] at hpl hval
      have e6 := opb (o := 6) (b := 0) (by decide) (by
        have h := hpl 0 (by decide)
        rwa [off, off, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at h)
      have hfl : flagN.eval (rO.envAt k g st.data) = J.val j .flag := ?_
      refine go hcN (fun c hc => ?_) hfl
      · rcases List.mem_cons.mp hc with rfl | hc
        swap
        · rcases List.mem_cons.mp hc with rfl | hc
          · exact htg
          · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
            exact hfb hfl c0 hc0
        show (!CmpOp.apply .eq .W8 ((Sym.load 24 6 1).eval (rO.envAt k g st.data)) (BitVec.ofNat 64 1)) = true
        rw [e6]
        decide
      · rw [hval, flagN, flagE_eval rfl e2 e3 e4 e5, ← flagN_all]
        show flagW _ _ _ _ (UnOp.apply (.zext .W8) .W32 ((Sym.load 24 1 1).eval (rO.envAt k g st.data))) = _
        rw [e1]
    | some c =>
      rw [hplc] at hpl hval
      have h6 := hpl 0 (by show 0 < 2; decide)
      have h7 := hpl 1 (by show 1 < 2; decide)
      rw [off, off, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at h6 h7
      have e6 := opb (o := 6) (b := 1) (by decide) h6
      have e7 := opb (o := 7) (b := UInt8.ofNat (2 * c.val)) (by decide) h7
      have hfl : flagS.eval (rO.envAt k g st.data) = J.val j .flag := ?_
      refine go hcS (fun c' hc => ?_) hfl
      · rcases List.mem_cons.mp hc with rfl | hc
        swap
        · rcases List.mem_cons.mp hc with rfl | hc
          · exact htg
          · rcases List.mem_cons.mp hc with rfl | hc
            · show (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (UnOp.apply (.zext .W8) .W32
                ((Sym.load 24 7 1).eval (rO.envAt k g st.data))) (BitVec.ofNat 64 18446744073709551601))
                  (BitVec.ofNat 64 0)) = false
              rw [e7]
              exact placeBad_all c
            · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
              exact hfb hfl c0 hc0
        show (!CmpOp.apply .eq .W8 ((Sym.load 24 6 1).eval (rO.envAt k g st.data)) (BitVec.ofNat 64 1)) = false
        rw [e6]
        decide
      · rw [hval, flagS, flagE_eval rfl e2 e3 e4 e5, ← flagS_all]
        show flagW _ _ _ _ (BinOp.apply .or .W64 (UnOp.apply (.zext .W8) .W32
          ((Sym.load 24 1 1).eval (rO.envAt k g st.data))) (BinOp.apply .shl .W64 (BitVec.ofNat 64 1)
            (BinOp.apply .merge .W8 (BinOp.apply .shr .W32 (UnOp.apply (.zext .W8) .W32
              ((Sym.load 24 7 1).eval (rO.envAt k g st.data))) (BitVec.ofNat 64 1)) (BinOp.apply .add .W8
                (BitVec.ofNat 64 5) (BinOp.apply .shr .W32 (UnOp.apply (.zext .W8) .W32
                  ((Sym.load 24 7 1).eval (rO.envAt k g st.data))) (BitVec.ofNat 64 1)))))) = _
        rw [e1, e7]
        rfl
  · -- no `KECCAK`: a panic
    have htag : tagC.eval (rO.envAt k g st.data) = true := by
      have hw1 : WordAt J.m0.dmem (g 27 + BitVec.ofNat 64 0) 1 (opTag (J.a.prog.getD (J.kr j).pc default)) := by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact OpAt.tagWord hop
      have e : (Sym.load 24 0 1).eval (rO.envAt k g st.data) =
          BitVec.ofNat 64 (opTag (J.a.prog.getD (J.kr j).pc default)) :=
        ProverAsm.Commit.X64.LeafHash.load_of_wordAt (by decide) (by
          rw [b24]
          exact wordAt_agree hw1 fun u hu => by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            exact reads_same hJ.pre hJ.s8 hcA.k hA (hrd _ (by omega)).1)
      show (!CmpOp.apply .eq .W8 ((Sym.load 24 0 1).eval (rO.envAt k g st.data)) (BitVec.ofNat 64 5)) = true
      rw [e]
      generalize J.a.prog.getD (J.kr j).pc default = o at hkk ⊢
      cases o with
      | keccak mm tail b8 cap out x f => exact absurd ⟨mm, tail, b8, cap, out, x, f, rfl⟩ hkk
      | _ => rfl
    refine walkK hp hJ hcA.k hA hw hret (allOf_of_forall fun l hl st' ⟨hm, hc, hs⟩ => ?_)
    have h := List.all_eq_true.mp hnk l hl
    unfold nkLeaf at h
    split at h
    · simp only [Bool.and_eq_true] at h
      have h1 := mem_of_allOf hc (List.contains_iff_mem.mp h.1)
      rw [show onceS.eval (rO.envAt k g st.data) = false from once] at h1
      cases h1
    · rename_i n hr
      rw [hr] at hs
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨hd, hrsp⟩ | h
      · exact (stop_leaf hJ.pre hJ.s8 hcA.k hA hm hrsp (row_stop hp n (List.contains_iff_mem.mp hd)) hs).monoR
          fun _ h => .inl (hst.op j hO.hj hkk _ h)
      · have h1 := mem_of_allOf hc (List.contains_iff_mem.mp h)
        rw [show tagC.eval (rO.envAt k g st.data) = true from htag] at h1
        cases h1
    · cases h

end

end

end ProverAsm.Layout.FillJob.Keccak
