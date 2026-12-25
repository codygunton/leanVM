module

public import ProverX64V3Clmul.Execute.ExecOnce.LoopCmp
import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.Values
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): the match was another name (543, and 551's other name)

- `AftMiss`: where the run goes: the next match of the group (537), the next group (525), or, at an `EMPTY` byte, the
  miss (612);
- `else_match`, `else_miss`, `else_group`: the three edges, from any cut with the group's and the bucket's windows;
- `c543_step`: 543: another length, as above, else `bcmp`'s return (551).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Pool.Fixups (byteV movmsk_cmpeq_getLsbD movmsk_cmpeq_lt)
open ProverX64V3Clmul.Execute.WalkMem.Spread (byteV_onesL)

@[expose] public section

/-- **After a match that is another name**, `m` the matches it was the lowest of. -/
def AftMiss [Host] (k : Nat) (c : Call) (D : BitVec 64 → Prop) (g0 g1 : Nat → BitVec 64) (bl : List Region)
    (M : DataMem → Prop) (e p : BitVec 64) (s : String) (v : Nat) (ctrl : BitVec 64)
    (t : HashTable.RawTable String Nat) (tm : String → Option Nat) (n m : Nat) (st' : MachineState) : Prop :=
  (tm s = none ∧ ∃ g', ProbeG g1 e p s v ctrl t n g' ∧ AtD k c D c612 (PAft c g0 bl M) g' st') ∨
  (Seen t s (n + 1) ∧ ∃ g', ProbeG g1 e p s v ctrl t (n + 1) g' ∧ AtD k c D p525 (PAft c g0 bl M) g' st') ∨
  ∃ m' g', m' < m ∧ Left t s n m' ∧ MatchG g1 e p s v ctrl t n m' g' ∧ AtD k c D b537 (PAft c g0 bl M) g' st'

/-- The next group's position before the mask. -/
def nxS : Sym := .bin .add .W64 (.lit 16) (.bin .add .W64 (.var 98) (.var 126))

def σGr : List (Nat × Sym) :=
  [(97, nxS), (98, .bin .add .W64 (.lit 16) (.var 98)),
    (124, .bin .add .W64 (.var 62) (.bin .and .W64 nxS (.var 63)))]

/-- The windows of 543 and of 551. -/
structure BktCut (A : Cut2) : Prop where
  rs : A.rs = rs2 ++ [(124, 16), (128, 24)]
  dirty : A.dirty = lim0
  bounds : A.bounds = frameAl
  labels : A.labels = labels2

end

public section

theorem bkt543 : BktCut c543 := ⟨rfl, rfl, rfl, rfl⟩

theorem bkt551 : BktCut c551 := ⟨rfl, rfl, rfl, rfl⟩

theorem ok_c543E : edgeOk2 [(125, clrS)] c543 b537 12 wk543.S0 lim0 = true ∧
    edgeOk2 [] c543 c612 12 wk543.S1 lim0 = true ∧ edgeOk2 σGr c543 p525 12 wk543.S2 lim0 = true :=
  ⟨ok_c543F.1, ok_c543F.2.1, ok_c543F.2.2.1⟩

section
variable [Kraken.Labels] {E : Env} {t : HashTable.RawTable String Nat} {s : String} {n : Nat}

theorem emp2S_lt : (emp2S.eval E).toNat < 2 ^ 16 := movmsk_cmpeq_lt _ _

/-- **The `EMPTY` mask of the group in the ghosts** is zero exactly when there is none. -/
theorem emp2S_zero (hg : ∀ j < 16, (E.vars (133 + j / 8)).toNat / 2 ^ (8 * (j % 8)) % 256 = (grpB t s n j).toNat) :
    (emp2S.eval E).toNat = 0 ↔ ∀ j < 16, grpB t s n j ≠ HashTable.ctrlEmpty := by
  have hb : ∀ j < 16, byteV E [.var 133, .var 134] j = (grpB t s n j).toNat := fun j hj ↦ by
    rw [← hg j hj]
    unfold byteV
    rcases (by omega : j / 8 = 0 ∨ j / 8 = 1) with h | h
    · rw [h, show vlaneAt [.var 133, .var 134] 0 = .var 133 from rfl, show (Sym.var 133).eval E = E.vars 133 from rfl]
    · rw [h, show vlaneAt [.var 133, .var 134] 1 = .var 134 from rfl, show (Sym.var 134).eval E = E.vars 134 from rfl]
  have hbit : ∀ i < 16, (emp2S.eval E).toNat.testBit i = decide (grpB t s n i = HashTable.ctrlEmpty) := fun i hi ↦ by
    rw [← BitVec.getLsbD, emp2S, movmsk_cmpeq_getLsbD, decide_eq_true hi, Bool.true_and, hb i hi,
      show byteV E (mkLanes 2 fun _ ↦ .lit 18446744073709551615) i = 0xFF from byteV_onesL hi]
    exact dec_byte _ HashTable.ctrlEmpty
  constructor
  · intro h j hj he
    have := hbit j hj
    rw [h, Nat.zero_testBit, decide_eq_true he] at this
    cases this
  · intro h
    refine Nat.eq_of_testBit_eq fun i ↦ ?_
    rw [Nat.zero_testBit]
    by_cases hi : i < 16
    · rw [hbit i hi, decide_eq_false (h i hi)]
    · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le emp2S_lt (Nat.pow_le_pow_right (by decide) (by omega)))

end

variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop} {bl : List Region} {M : DataMem → Prop}
  {g0 g g1 : Nat → BitVec 64} {st st' : MachineState} {ctrl : BitVec 64} {t : HashTable.RawTable String Nat}
  {tm : String → Option Nat} {X : Region} {o : Nat} {e p : BitVec 64} {s : String} {v n m b : Nat}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {S : SState}

/-- **Another match of the group** (537). -/
theorem else_match (he : Entry c) (hl : EoLabs c) (hC : BktCut A) (hM : HeldM c bl M) (hT : TabIn bl M ctrl t tm)
    (hG : MatchG g1 e p s v ctrl t n m g) (hL : Left t s n (m &&& (m - 1))) (hA : AtD k c D A P g st)
    (hP : PAft c g0 bl M g st.data) (hk : edgeOk2 [(125, clrS)] A b537 12 S lim0 = true)
    (hm : Match (A.envAt k g st.data) S st'.data) (hc : moreS.eval (A.envAt k g st.data) = true)
    (hpc : st'.pc = Host.addrOf (k + b537.i)) : AftMiss k c D g0 g1 bl M e p s v ctrl t tm n m st' := by
  have h125 : (A.envAt k g st.data).vars 125 = BitVec.ofNat 64 m := hG.bits
  have hz := (clrZ_eval (E := A.envAt k g st.data) h125 hG.ne hG.lt).symm.trans hc
  have hne : m &&& (m - 1) ≠ 0 := fun h ↦ by
    rw [h] at hz
    exact absurd hz (by decide)
  have hle : m &&& (m - 1) ≤ m - 1 := Nat.and_le_right
  have hpos := Nat.pos_of_ne_zero hG.ne
  have hlt := hG.lt
  have hoff : ∀ j, j ≠ 125 → gOf [(125, clrS)] (A.envAt k g st.data) j = g j := fun j hj ↦ gOf_off (by
    rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hj]
    rfl)
  have hv : gOf [(125, clrS)] (A.envAt k g st.data) 125 = BitVec.ofNat 64 (m &&& (m - 1)) :=
    (gOf_at rfl).trans (clrS_eval h125 hG.ne hG.lt)
  have hg62 := (hoff 62 (by decide)).trans hG.pr.ctrl
  have hg126 := (hoff 126 (by decide)).trans hG.at_
  have hg124 := (hoff 124 (by decide)).trans hG.base
  have hB := edge_D he (A := A) (B := b537) (mB := [(124, 16)]) hC.rs rfl hC.dirty rfl hC.bounds rfl
    (σ := [(125, clrS)]) (by decide) hk hA hP hM hm hpc
    (fun hL _ ↦ by
      obtain ⟨σ', hrt⟩ := hL.rt
      obtain ⟨w1, w2, w3⟩ := group_win hrt hT (probeAt_le t (strFoldHash s) n)
      rw [← hg124] at w1 w2 w3
      exact fresh_blk he hl hC.rs hC.labels hA (w := 124) rfl rfl (rs2_gOf (by decide)) (by decide) w1 w2 w3)
    (fun q hq ↦ by
      generalize gOf [(125, clrS)] (A.envAt k g st.data) = g' at hg62 hg126 hg124 ⊢
      simp only [b537, both, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · refine Eq.trans ?_ (BitVec.add_zero _).symm
        show BinOp.apply .add .W64 (g' 62) (g' 126) = g' 124
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [hg62, hg126, hg124]
      · refine Eq.trans ?_ (BitVec.add_zero _).symm
        show BinOp.apply .add .W64 (g' 126) (g' 62) = g' 124
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [hg62, hg126, hg124, BitVec.add_comm])
  refine .inr (.inr ⟨m &&& (m - 1), _, by omega, hL, ?_, hB⟩)
  generalize gOf [(125, clrS)] (A.envAt k g st.data) = g' at hoff hv hg62 hg124 hg126 ⊢
  exact
    { pr :=
        { gh :=
            { keep := fun j hj ↦ (hoff j (by omega)).trans (hG.pr.gh.keep j hj)
              fin := (hoff 120 (by decide)).trans hG.pr.gh.fin
              ent := (hoff 73 (by decide)).trans hG.pr.gh.ent
              len := (hoff 94 (by decide)).trans hG.pr.gh.len
              ptr := (hoff 96 (by decide)).trans hG.pr.gh.ptr }
          ctrl := hg62
          mask := (hoff 63 (by decide)).trans hG.pr.mask
          hash := (hoff 99 (by decide)).trans hG.pr.hash
          pos := by
            rw [hoff 97 (by decide), hoff 63 (by decide)]
            exact hG.pr.pos
          stride := (hoff 98 (by decide)).trans hG.pr.stride
          next := (hoff 121 (by decide)).trans hG.pr.next
          cnt := (hoff 123 (by decide)).trans hG.pr.cnt }
      base := hg124
      bits := hv
      at_ := hg126
      grp := fun j hj ↦ by
        rw [hoff (133 + j / 8) (by omega)]
        exact hG.grp j hj
      lt := by omega
      ne := hne }

/-- The last match gone: none is left. -/
theorem left_none (hG : MatchG g1 e p s v ctrl t n m g) (hL : Left t s n (m &&& (m - 1)))
    (hc : moreS.eval (A.envAt k g st.data) = false) : Left t s n 0 := by
  have h125 : (A.envAt k g st.data).vars 125 = BitVec.ofNat 64 m := hG.bits
  have hz := (clrZ_eval (E := A.envAt k g st.data) h125 hG.ne hG.lt).symm.trans hc
  have h0 : m &&& (m - 1) = 0 := by simpa using hz
  rwa [h0] at hL

/-- **No match left, an `EMPTY` byte** (612): the name is not in the map. -/
theorem else_miss (he : Entry c) (hC : BktCut A) (hM : HeldM c bl M) (hT : TabIn bl M ctrl t tm)
    (hG : MatchG g1 e p s v ctrl t n m g) (hS : Seen t s n) (hL : Left t s n 0) (hA : AtD k c D A P g st)
    (hP : PAft c g0 bl M g st.data) (hk : edgeOk2 [] A c612 12 S lim0 = true)
    (hm : Match (A.envAt k g st.data) S st'.data)
    (hc : (SBool.not (zeroS emp2S)).eval (A.envAt k g st.data) = true)
    (hpc : st'.pc = Host.addrOf (k + c612.i)) : AftMiss k c D g0 g1 bl M e p s v ctrl t tm n m st' := by
  have hz : (!decide ((emp2S.eval (A.envAt k g st.data)).toNat = 0)) = true :=
    (congrArg (!·) (zeroS_eval (E := A.envAt k g st.data) (M := emp2S) emp2S_lt)).symm.trans hc
  have h1 : (emp2S.eval (A.envAt k g st.data)).toNat ≠ 0 := by simpa using hz
  have hmiss : tm s = none := by
    by_contra hne
    exact h1 ((emp2S_zero (E := A.envAt k g st.data) hG.grp).mpr fun j hj hje ↦
      hne (hS.miss hT.rep (hL.none hT.rep) hj hje))
  have hB := edge_D he (A := A) (B := c612) (mB := []) hC.rs rfl hC.dirty rfl hC.bounds rfl
    (σ := []) (by decide) hk hA hP hM hm hpc (fun _ _ ↦ fresh2_none (by decide)) (fun q hq ↦ by cases hq)
  have hg0 : gOf [] (A.envAt k g st.data) = g := funext fun _ ↦ rfl
  rw [hg0] at hB
  exact .inl ⟨hmiss, g, hG.pr, hB⟩

/-- **No match left, no `EMPTY` byte**: the next group (525). -/
theorem else_group (he : Entry c) (hl : EoLabs c) (hC : BktCut A) (hM : HeldM c bl M) (hT : TabIn bl M ctrl t tm)
    (hG : MatchG g1 e p s v ctrl t n m g) (hS : Seen t s n) (hL : Left t s n 0) (hA : AtD k c D A P g st)
    (hP : PAft c g0 bl M g st.data) (hk : edgeOk2 σGr A p525 12 S lim0 = true)
    (hm : Match (A.envAt k g st.data) S st'.data)
    (hc : (SBool.not (zeroS emp2S)).eval (A.envAt k g st.data) = false)
    (hpc : st'.pc = Host.addrOf (k + p525.i)) : AftMiss k c D g0 g1 bl M e p s v ctrl t tm n m st' := by
  have hz : (!decide ((emp2S.eval (A.envAt k g st.data)).toNat = 0)) = false :=
    (congrArg (!·) (zeroS_eval (E := A.envAt k g st.data) (M := emp2S) emp2S_lt)).symm.trans hc
  have h1 : (emp2S.eval (A.envAt k g st.data)).toNat = 0 := by simpa using hz
  have hS' := hS.next (hL.none hT.rep) ((emp2S_zero (E := A.envAt k g st.data) hG.grp).mp h1)
  have hx : nxS.eval (A.envAt k g st.data) = BitVec.ofNat 64 (t.probeAt (strFoldHash s) n + 16 * n + 16) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (BinOp.apply .add .W64 (g 98) (g 126)) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hG.at_, hG.pr.stride, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact congrArg _ (by omega)
  have hpos : BitVec.ofNat 64 (t.probeAt (strFoldHash s) n + 16 * n + 16) &&& BitVec.ofNat 64 t.mask =
      BitVec.ofNat 64 (t.probeAt (strFoldHash s) (n + 1)) := and_ofNat _ _
  have h97 : gOf σGr (A.envAt k g st.data) 97 = BitVec.ofNat 64 (t.probeAt (strFoldHash s) n + 16 * n + 16) :=
    (gOf_at rfl).trans hx
  have h98 : gOf σGr (A.envAt k g st.data) 98 = BitVec.ofNat 64 (16 * (n + 1)) := by
    refine (gOf_at (x := .bin .add .W64 (.lit 16) (.var 98)) rfl).trans ?_
    show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 98) = _
    rw [hG.pr.stride]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add]
    exact congrArg _ (by omega)
  have h124 : gOf σGr (A.envAt k g st.data) 124 = ctrl + BitVec.ofNat 64 (t.probeAt (strFoldHash s) (n + 1)) := by
    refine (gOf_at (x := .bin .add .W64 (.var 62) (.bin .and .W64 nxS (.var 63))) rfl).trans ?_
    show BinOp.apply .add .W64 (g 62) (BinOp.apply .and .W64 (nxS.eval (A.envAt k g st.data)) (g 63)) = _
    rw [hx, hG.pr.ctrl, hG.pr.mask]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hpos]
  have hoff : ∀ j, j ≠ 97 → j ≠ 98 → j ≠ 124 → gOf σGr (A.envAt k g st.data) j = g j := fun j h1 h2 h3 ↦ gOf_off (by
    rw [σGr, List.lookup_cons, beq_eq_false_iff_ne.mpr h1, List.lookup_cons, beq_eq_false_iff_ne.mpr h2,
      List.lookup_cons, beq_eq_false_iff_ne.mpr h3]
    rfl)
  have hg62 := (hoff 62 (by decide) (by decide) (by decide)).trans hG.pr.ctrl
  have hg63 := (hoff 63 (by decide) (by decide) (by decide)).trans hG.pr.mask
  have hB := edge_D he (A := A) (B := p525) (mB := [(124, 16)]) hC.rs rfl hC.dirty rfl hC.bounds rfl
    (σ := σGr) (by decide) hk hA hP hM hm hpc
    (fun hL _ ↦ by
      obtain ⟨σ', hrt⟩ := hL.rt
      obtain ⟨w1, w2, w3⟩ := group_win hrt hT (probeAt_le t (strFoldHash s) (n + 1))
      rw [← h124] at w1 w2 w3
      exact fresh_blk he hl hC.rs hC.labels hA (w := 124) rfl rfl (rs2_gOf (by decide)) (by decide) w1 w2 w3)
    (fun q hq ↦ by
      generalize gOf σGr (A.envAt k g st.data) = g' at hg62 hg63 h97 h124 ⊢
      simp only [p525, both, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · refine Eq.trans ?_ (BitVec.add_zero _).symm
        show BinOp.apply .add .W64 (g' 62) (BinOp.apply .and .W64 (g' 97) (g' 63)) = g' 124
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [hg62, hg63, h97, h124, hpos]
      · refine Eq.trans ?_ (BitVec.add_zero _).symm
        show BinOp.apply .add .W64 (BinOp.apply .and .W64 (g' 97) (g' 63)) (g' 62) = g' 124
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [hg62, hg63, h97, h124, hpos, BitVec.add_comm])
  refine .inr (.inl ⟨hS', _, ?_, hB⟩)
  generalize gOf σGr (A.envAt k g st.data) = g' at hoff hg62 hg63 h97 h98 ⊢
  exact
    { gh :=
        { keep := fun j hj ↦ (hoff j (by omega) (by omega) (by omega)).trans (hG.pr.gh.keep j hj)
          fin := (hoff 120 (by decide) (by decide) (by decide)).trans hG.pr.gh.fin
          ent := (hoff 73 (by decide) (by decide) (by decide)).trans hG.pr.gh.ent
          len := (hoff 94 (by decide) (by decide) (by decide)).trans hG.pr.gh.len
          ptr := (hoff 96 (by decide) (by decide) (by decide)).trans hG.pr.gh.ptr }
      ctrl := hg62
      mask := hg63
      hash := (hoff 99 (by decide) (by decide) (by decide)).trans hG.pr.hash
      pos := by rw [h97, hg63, hpos]
      stride := h98
      next := (hoff 121 (by decide) (by decide) (by decide)).trans hG.pr.next
      cnt := (hoff 123 (by decide) (by decide) (by decide)).trans hG.pr.cnt }

/-- **543's step**: a key of another length, past the match; else `bcmp`'s return (551). -/
theorem c543_step (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hbcmp : BcmpSpec c.S) (hdk : DfKept)
    (H : NmH c bl M X o e p s) (hT : TabIn bl M ctrl t tm) (hE : TabEnt M ctrl t) (hS : Seen t s n)
    (hL : Left t s n m) (hG : BktG g1 e p s v ctrl t n m b g) (hA : AtD k c D c543 (PAft c g0 bl M) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AftMiss k c D g0 g1 bl M e p s v ctrl t tm n m st' ∨
      ∃ g', BktG g1 e p s v ctrl t n m b g' ∧ ((g' 129).setWidth 32 = 0 ↔ t.key (grpI t s n b) = s) ∧
        AtD k c D c551 (PAft c g0 bl M) g' st') st := by
  have hP : PAft c g0 bl M g st.data := hA.p
  obtain ⟨k0, k1, k2⟩ := ok_c543E
  -- another length is another key
  have hkey : lenNe.eval (c543.envAt k g st.data) = true → t.key (grpI t s n b) ≠ s := fun hc hk ↦ by
    obtain ⟨q, -, hq⟩ := hE (grpI t s n b) Nat.and_le_right (hL.full hT.rep hG.bit)
    obtain ⟨-, w8, -, -⟩ := hq _ hP.mem
    have b13 : (c543.envAt k g st.data).base 13 = g 128 :=
      Env.base_eq (show (c543.envAt k g st.data).regions[13]? = some (g 128, 24) from rfl)
    have l8 : (c543.envAt k g st.data).load 13 8 8 = BitVec.ofNat 64 (t.key (grpI t s n b)).utf8ByteSize := by
      rw [ProverX64V3Clmul.Pool.load_eq_wordOf, b13, hG.bkt]
      exact congrArg (BitVec.ofNat 64) w8.2
    have h2 : (!(low .W64 ((c543.envAt k g st.data).load 13 8 8) == low .W64 (g 94))) = true := hc
    rw [low_W64, low_W64, l8, hk, hG.mt.pr.gh.len, beq_self_eq_true] at h2
    cases h2
  refine At2.walk hp hA wk543C ⟨trivial, trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · exact .done _ (.inl (else_match he hl bkt543 H.held hT hG.mt (hG.drop hL (hkey hc.2.1)) hA hP k0 hm hc.1 hpc))
  · exact .done _ (.inl (else_miss he bkt543 H.held hT hG.mt hS
      (left_none hG.mt (hG.drop hL (hkey hc.2.2.1)) hc.2.1) hA hP k1 hm hc.1 hpc))
  · exact .done _ (.inl (else_group he hl bkt543 H.held hT hG.mt hS
      (left_none hG.mt (hG.drop hL (hkey hc.2.2.1)) hc.2.1) hA hP k2 hm hc.1 hpc))
  · refine (c543_call he hl hbcmp hdk H hT hE hL hG hA hm hpc hc.1).mono fun st2 ⟨g', hg, hiff, hB⟩ ↦
      .inr ⟨g', ⟨hG.mt.of fun j hj ↦ hg j (by omega), hG.bit, hG.low, (hg 128 (by decide)).trans hG.bkt⟩, hiff, hB⟩

#guard_axioms c543_step

end

end ProverX64V3Clmul.Execute.ExecOnce
