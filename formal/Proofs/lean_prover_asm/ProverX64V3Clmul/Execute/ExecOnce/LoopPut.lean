module

public import ProverX64V3Clmul.Execute.ExecOnce.LoopLook
import ProverX64V3Clmul.Execute.ExecOnce.LoopIds
import ProverX64V3Clmul.Execute.ExecOnce.Steps4
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): a name's id written (586)

- `HitW`: what the two writes make of the memory's facts: the stream's pops, `v` more, and the part's id `j`;
- `NxtG`: the ghosts after them, one more id;
- `c586_step`: to the next name (595), or, after the last, to 789.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob (strFoldHash)

@[expose] public section

/-- **The two writes**: stream `w`'s pops from `pw` to `v + pw`, the part's id `j` set to `w`. -/
structure HitW (c : Call) (bl : List Region) (M M' : DataMem → Prop) (Xp Xi : Region) (w j v pw : Nat) : Prop where
  cur : ∀ d, M d → WordAt d (Xp.1 + BitVec.ofNat 64 (8 * w)) 8 pw
  sum : v + pw < 2 ^ 64
  wLt : w < 2 ^ 32
  push : ∀ d d', M d → (∀ a, Held c bl a → ¬ InRange (Xp.1 + BitVec.ofNat 64 (8 * w)) 8 a →
    ¬ InRange (Xi.1 + BitVec.ofNat 64 (4 * j)) 4 a → d'.get? a = d.get? a) →
    WordAt d' (Xp.1 + BitVec.ofNat 64 (8 * w)) 8 (v + pw) → WordAt d' (Xi.1 + BitVec.ofNat 64 (4 * j)) 4 w → M' d'

/-- **At 612, a name not in the map**: what is known of the ghosts, whatever the table (the empty one too). -/
structure NamG (g1 : Nat → BitVec 64) (e p : BitVec 64) (s : String) (v : Nat) (g : Nat → BitVec 64) : Prop where
  gh : HshG g1 e p s.utf8ByteSize g
  hash : g 99 = BitVec.ofNat 64 (strFoldHash s)
  next : g 121 = e + BitVec.ofNat 64 24
  cnt : g 123 = BitVec.ofNat 64 v

/-- **At 586, for a found or a new name alike**: its id `w`, its pops `v`, the next name; no word of the table, which an
insert replaces. `g1` are the ghosts of the streams' state at 586. -/
structure PutG (g1 : Nat → BitVec 64) (e : BitVec 64) (v w j : Nat) (Xp Xi : Region) (g : Nat → BitVec 64) : Prop where
  keep : ∀ i < 91, g i = g1 i
  fin : g 120 = g1 120
  next : g 121 = e + BitVec.ofNat 64 24
  cnt : g 123 = BitVec.ofNat 64 v
  id : g 130 = BitVec.ofNat 64 w
  id' : g 162 = BitVec.ofNat 64 w
  pop : g 131 = Xp.1 + BitVec.ofNat 64 (8 * w)
  slot : g 132 = Xi.1 + BitVec.ofNat 64 (4 * j)

/-- **The ghosts with `j + 1` ids**, `g1` those at the name's start. -/
structure NxtG (g1 : Nat → BitVec 64) (j : Nat) (g : Nat → BitVec 64) : Prop where
  keep : ∀ i < 91, i ≠ 73 → i ≠ 74 → g i = g1 i
  fin : g 120 = g1 120
  len : g 74 = BitVec.ofNat 64 (j + 1)

def σE : List (Nat × Sym) := [(74, .bin .add .W64 (.var 74) (.lit 1))]

def σN : List (Nat × Sym) := [(73, .var 121), (74, .bin .add .W64 (.var 74) (.lit 1))]

end

public section

theorem ok_c586E : edgeOk2 σE c586 c789 12 wk586.S0 (lim0 ++ [(12, 0, 8), (13, 0, 4)]) = true ∧
    edgeOk2 σN c586 nm82 12 wk586.S0 (lim0 ++ [(12, 0, 8), (13, 0, 4)]) = true := ok_c586F

theorem ProbeG.nam {g1 g : Nat → BitVec 64} {e p ctrl : BitVec 64} {s : String} {v n : Nat}
    {t : HashTable.RawTable String Nat} (h : ProbeG g1 e p s v ctrl t n g) : NamG g1 e p s v g :=
  ⟨h.gh, h.hash, h.next, h.cnt⟩

/-- A name's facts, for more blocks and a stronger memory fact. -/
theorem NmH.mono {c : Call} {bl bl' : List Region} {M M' : DataMem → Prop} {X : Region} {o : Nat} {e p : BitVec 64}
    {s : String} (h : NmH c bl M X o e p s) (hb : ∀ x ∈ bl, x ∈ bl') (hM' : HeldM c bl' M') (hM : ∀ d, M' d → M d) :
    NmH c bl' M' X o e p s :=
  { h with
    blk := hb _ h.blk
    held := hM'
    ref := fun d hd ↦ h.ref d (hM d hd) }

theorem HitG.put {g1 g : Nat → BitVec 64} {e p ctrl : BitVec 64} {s : String} {v n w j : Nat} {Xp Xi : Region}
    {t : HashTable.RawTable String Nat} (h : HitG g1 e p s v ctrl t n w j Xp Xi g) : PutG g1 e v w j Xp Xi g :=
  ⟨h.pr.gh.keep, h.pr.gh.fin, h.pr.next, h.pr.cnt, h.id, h.id', h.pop, h.slot⟩

variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop} {bl : List Region} {M M' : DataMem → Prop}
  {g0 g g1 : Nat → BitVec 64} {st : MachineState} {X Xp Xi : Region} {o : Nat} {e p : BitVec 64} {s : String}
  {v np j w pw : Nat} {tm : String → Option Nat}

/-- **586's step**: the pops counted and the id written; to the next name (595), or to 789 after the last. -/
theorem c586_step (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (H : NmH c bl M X o e p s)
    (hH : HitH bl g1 tm Xp Xi np j) (hw : w < np) (hW : HitW c bl M M' Xp Xi w j v pw)
    (hnx : e + BitVec.ofNat 64 24 ≠ g1 120 → o + 48 ≤ X.2) (hG : PutG g1 e v w j Xp Xi g)
    (hA : AtD k c D c586 (PAft c g0 bl M) g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (e + BitVec.ofNat 64 24 = g1 120 ∧ ∃ g', NxtG g1 j g' ∧ AtD k c D c789 (PAft c g0 bl M') g' st') ∨
      (e + BitVec.ofNat 64 24 ≠ g1 120 ∧ ∃ g', NxtG g1 j g' ∧ g' 73 = e + BitVec.ofNat 64 24 ∧
        AtD k c D nm82 (PAft c g0 bl M') g' st')) st := by
  have hP : PAft c g0 bl M g st.data := hA.p
  have hrs : c586.rs = baseRs ++ [(52, 32), (156, 16), (131, 8), (132, 4)] := rfl
  obtain ⟨k0, k1⟩ := ok_c586E
  obtain ⟨m12, m13⟩ := hit_memF
  have hpLe := hH.pLe
  have r12 : (c586.envAt k g st.data).regions[12]? = some (g 131, 8) := rfl
  have r13 : (c586.envAt k g st.data).regions[13]? = some (g 132, 4) := rfl
  obtain ⟨σ', hrt⟩ := hP.rt
  obtain ⟨-, -, a3, a4⟩ := slot_heap hrt hH.pB (o := 8 * w) (n := 8) (by omega) (by decide)
  obtain ⟨-, -, c3, c4⟩ := slot_heap hrt hH.iB (o := 4 * j) (n := 4) hH.iLe (by decide)
  rw [← hG.pop] at a3 a4
  rw [← hG.slot] at c3 c4
  -- the new count
  have b12 : (c586.envAt k g st.data).base 12 = g 131 := Env.base_eq r12
  have hsum : (Sym.bin .add .W64 (.var 123) (.load 12 0 8)).eval (c586.envAt k g st.data) =
      BitVec.ofNat 64 (v + pw) := by
    show BinOp.apply .add .W64 (g 123) ((c586.envAt k g st.data).load 12 0 8) = _
    rw [load12 b12 rfl (v := pw) (by rw [BitVec.add_zero, hG.pop]; exact hW.cur _ hP.mem), hG.cnt]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add]
  have hvt : (BitVec.ofNat 64 (v + pw)).toNat = v + pw := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hW.sum]
  have hwt : ((Sym.un .trunc .W32 (.var 162)).eval (c586.envAt k g st.data)).toNat = w := by
    show (UnOp.apply .trunc .W32 (g 162)).toNat = w
    rw [hG.id']
    exact trunc32_toNat hW.wLt
  -- what the leaf leaves
  have hfin : ∀ st' : MachineState, Match (c586.envAt k g st.data) wk586.S0 st'.data →
      st'.data.df = false ∧ (∃ σ1, c.fr.RtNow σ1 bl st'.data) ∧ M' st'.data.dmem := fun st' hm ↦ by
    have hin := edgeOk2_within k0
    refine ⟨hm.df.trans hP.df, ⟨σ', rtNow_leaf hA hrt hm hin fun q hq b sz hb ↦ ?_⟩,
      hW.push _ _ hP.mem (fun a ha h1 h2 ↦ ?_) ?_ ?_⟩
    · rcases List.mem_append.mp hq with h | h
      · exact frame_writes he hrs hA hrt q h b sz hb
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (r12.symm.trans hb))
          exact ⟨Nat.le_refl _, a4⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (r13.symm.trans hb))
          exact ⟨Nat.le_refl _, c4⟩
    · refine hm.sameOutside_within hA.wf hin a fun h ↦ ?_
      rcases inLim_append.mp h with h | ⟨q, hq, b, sz, hb, h3, h4⟩
      · exact held_off he hrs hA hrt ha h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (r12.symm.trans hb))
          dsimp only at h3 h4
          obtain ⟨i, hi, rfl⟩ := addr_of_range (b := g 131) (a := a) (n := 8) (by omega) (by omega)
          rw [← hG.pop] at h1
          exact h1 (ProverX64V3Clmul.Hints.inRange_off0 hi)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (r13.symm.trans hb))
          dsimp only at h3 h4
          obtain ⟨i, hi, rfl⟩ := addr_of_range (b := g 132) (a := a) (n := 4) (by omega) (by omega)
          rw [← hG.slot] at h2
          exact h2 (ProverX64V3Clmul.Hints.inRange_off0 hi)
    · have hb := wordAt_bytes (d := st'.data.dmem) (a := Xp.1 + BitVec.ofNat 64 (8 * w))
        (x := BitVec.ofNat 64 (v + pw)) (n := 8) (by rw [hvt]; exact hW.sum) fun i hi ↦ by
          have h := write_var_byte hm r12 (o := 0) (n := 8) (by decide) m12 hi
          rw [hsum, hG.pop, Nat.zero_add] at h
          exact h
      rwa [hvt] at hb
    · have hb := wordAt_bytes (d := st'.data.dmem) (a := Xi.1 + BitVec.ofNat 64 (4 * j))
        (x := (Sym.un .trunc .W32 (.var 162)).eval (c586.envAt k g st.data)) (n := 4)
        (by rw [hwt]; exact hW.wLt) fun i hi ↦ by
          have h := write_var_byte hm r13 (o := 0) (n := 4) (by decide) m13 hi
          rw [hG.slot, Nat.zero_add] at h
          exact h
      rwa [hwt] at hb
  have hcov : ∀ {B : Cut2} {mB : List (Nat × Nat)} {g' : Nat → BitVec 64} {d' : MachineData}, B.rs = baseRs ++ mB →
      B.dirty = lim0 → g' 17 = g 17 → ∀ a, InLim (c586.envAt k g st.data)
        (c586.dirty ++ (lim0 ++ [(12, 0, 8), (13, 0, 4)])) a ∨ heap c g a ∨ D a →
        InLim (B.envAt k g' d') B.dirty a ∨ heap c g' a ∨ D a := fun {B mB g' d'} hB hdB h17 a ha ↦ by
    have hf := frame_covD (k := k) (c := c) (D := D) (A := c586) (B := B) hrs hB rfl hdB h17 (d := st.data) (d' := d') a
    rcases ha with h | h
    · rcases inLim_append.mp h with h | h
      · exact hf (.inl (inLim_append.mpr (.inl h)))
      · rcases inLim_append.mp h with h | ⟨q, hq, b, sz, hb, h3, h4⟩
        · exact hf (.inl (inLim_append.mpr (.inr h)))
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (r12.symm.trans hb))
            dsimp only at h3 h4
            obtain ⟨i, hi, rfl⟩ := addr_of_range (b := g 131) (a := a) (n := 8) (by omega) (by omega)
            exact .inr (.inl (a3 i hi))
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (r13.symm.trans hb))
            dsimp only at h3 h4
            obtain ⟨i, hi, rfl⟩ := addr_of_range (b := g 132) (a := a) (n := 4) (by omega) (by omega)
            exact .inr (.inl (c3 i hi))
    · exact hf (.inr h)
  have hcnd : (SBool.cmp .eq .W64 (.var 121) (.var 120)).eval (c586.envAt k g st.data) =
      decide (e + BitVec.ofNat 64 24 = g1 120) := by
    show (low .W64 (g 121) == low .W64 (g 120)) = _
    rw [low_W64, low_W64, hG.next, hG.fin, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  have hlen : (Sym.bin .add .W64 (.var 74) (.lit 1)).eval (c586.envAt k g st.data) = BitVec.ofNat 64 (j + 1) := by
    show BinOp.apply .add .W64 (g 74) (BitVec.ofNat 64 1) = _
    rw [hG.keep 74 (by decide), hH.len]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add]
  refine At2.walk hp hA wk586 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the last name
    have hlast := of_decide_eq_true (hcnd.symm.trans hc.1)
    obtain ⟨f1, f2, f3⟩ := hfin st' hm
    have hpc' : st'.pc = Host.addrOf (k + c789.i) := hpc
    have hoff : ∀ i, i ≠ 74 → gOf σE (c586.envAt k g st.data) i = g i := fun i hi ↦ gOf_off (by
      rw [σE, List.lookup_cons, beq_eq_false_iff_ne.mpr hi]
      rfl)
    have h74 : gOf σE (c586.envAt k g st.data) 74 = BitVec.ofNat 64 (j + 1) := (gOf_at rfl).trans hlen
    exact .done _ (.inl ⟨hlast, _,
      { keep := fun i hi _ h ↦ (hoff i h).trans (hG.keep i hi)
        fin := (hoff 120 (by decide)).trans hG.fin
        len := h74 },
      At2.next hA hm hpc' k0 (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
        (frameAl_carry (A := c586) (B := c789) (g := g) (d := st.data) (mA := [(131, 8), (132, 4)]) (mB := []) rfl rfl
          (hoff 17 (by decide)) (hoff 156 (by decide)) fun q hq ↦ hA.m.bounds q.1 q.2 hq)
        (hcov (B := c789) (mB := [(52, 32), (156, 16)]) rfl rfl (hoff 17 (by decide)))
        { df := f1
          ghosts := fun i hi ↦ (hoff i (by omega)).trans (hP.ghosts i hi)
          rt := f2
          mem := f3 }⟩)
  · -- another name
    have hlast := of_decide_eq_false (hcnd.symm.trans hc.1)
    obtain ⟨f1, f2, f3⟩ := hfin st' hm
    have hpc' : st'.pc = Host.addrOf (k + nm82.i) := hpc
    have hoff : ∀ i, i ≠ 73 → i ≠ 74 → gOf σN (c586.envAt k g st.data) i = g i := fun i h1 h2 ↦ gOf_off (by
      rw [σN, List.lookup_cons, beq_eq_false_iff_ne.mpr h1, List.lookup_cons, beq_eq_false_iff_ne.mpr h2]
      rfl)
    have h74 : gOf σN (c586.envAt k g st.data) 74 = BitVec.ofNat 64 (j + 1) := (gOf_at rfl).trans hlen
    have h73 : gOf σN (c586.envAt k g st.data) 73 = e + BitVec.ofNat 64 24 :=
      (gOf_at (x := .var 121) rfl).trans hG.next
    have h73' : gOf σN (c586.envAt k g st.data) 73 = X.1 + BitVec.ofNat 64 (o + 24) := by
      rw [h73, H.off, addr_add]
    obtain ⟨σ1, hrt1⟩ := f2
    obtain ⟨w1, w2, w3, -⟩ := slot_heap hrt1 H.blk (o := o + 24) (n := 24) (hnx hlast) (by decide)
    rw [← h73'] at w1 w2 w3
    exact .done _ (.inr ⟨hlast, _,
      { keep := fun i hi h1 h2 ↦ (hoff i h1 h2).trans (hG.keep i hi)
        fin := (hoff 120 (by decide) (by decide)).trans hG.fin
        len := h74 }, h73,
      At2.next hA hm hpc' k1
        (fresh_blk he hl (A := c586) (B := nm82) (more := [(131, 8), (132, 4)]) rfl rfl hA (w := 73) (n := 24) rfl rfl
          (rs2_gOf (by decide)) (by decide) w1 w2 w3)
        (fun q hq ↦ by
          obtain rfl : q = (.var 73, 12, 0) := List.mem_singleton.mp hq
          exact (BitVec.add_zero _).symm)
        (frameAl_carry (A := c586) (B := nm82) (g := g) (d := st.data) (mA := [(131, 8), (132, 4)]) (mB := [(73, 24)])
          rfl rfl (hoff 17 (by decide) (by decide)) (hoff 156 (by decide) (by decide))
          fun q hq ↦ hA.m.bounds q.1 q.2 hq)
        (hcov (B := nm82) (mB := [(52, 32), (156, 16), (73, 24)]) rfl rfl (hoff 17 (by decide) (by decide)))
        { df := f1
          ghosts := fun i hi ↦ (hoff i (by omega) (by omega)).trans (hP.ghosts i hi)
          rt := ⟨σ1, hrt1⟩
          mem := f3 }⟩)

#guard_axioms c586_step

end

end ProverX64V3Clmul.Execute.ExecOnce
