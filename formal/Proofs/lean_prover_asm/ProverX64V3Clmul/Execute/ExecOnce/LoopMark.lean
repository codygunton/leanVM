module

public import ProverX64V3Clmul.Execute.ExecOnce.LoopHit
public import ProverX64V3Clmul.Execute.ExecOnce.Walks6
import ProverX64V3Clmul.Execute.ExecOnce.LoopIds
import ProverX64V3Clmul.Execute.ExecOnce.Steps1
import ProverX64V3Clmul.Execute.ExecOnce.Steps4
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): the lists' marks (931 to 993)

`Plan::new` marks each list with the first stream of its ids that may be a loop's: one hint pops it, and it has more
than 21 entries (`may_be_loop`); a list without one gets `u32::MAX`. A list is 32 bytes: its hints' pointer and count,
its first id's index in `hint_streams`, its mark at 24. The code tests each id: `u32::MAX`, its pops, its stream's
entries.

- `MarkP`, `MarkH`: the four buffers and what the loop asks of a family `M l` of memory facts, `l` lists marked;
- `LoopS`, `MarkIs`: a stream that may be a loop's; the mark of a list;
- `mark_last`, `mark_more`, `scan_next`: the three ways out of a list's id; `c954_step`, `c974_step`, `c980_step`,
  `c987_step`: the steps, the panics of `hint_streams[..]`, `pops[s]` and `streams[s]` dead;
- `marks_all`: from 931 to 993 with every list marked.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.Execute.SegRun (Fr)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)

@[expose] public section

/-- **The marks' data**: the buffers of the lists (`L` of them), of `hint_streams` (`n` ids), of `pops` and of `streams`
(`S` each), their capacities; list `l`'s count and first id, id `j`, stream `s`'s pops, entries' pointer and count. -/
structure MarkP where
  lp : BitVec 64
  hp : BitVec 64
  pp : BitVec 64
  sp : BitVec 64
  L : Nat
  n : Nat
  S : Nat
  lcap : Nat
  hcap : Nat
  pcap : Nat
  scap : Nat
  ln : Nat → Nat
  fs : Nat → Nat
  y : Nat → Nat
  ps : Nat → Nat
  ep : Nat → BitVec 64
  el : Nat → Nat

/-- **Stream `s` may be a loop's**: one hint pops it, and it has more than 21 entries. -/
def LoopS (q : MarkP) (s : Nat) : Prop := s ≠ 4294967295 ∧ q.ps s = 1 ∧ q.ep s ≠ 0 ∧ 21 < q.el s

/-- **List `l`'s mark**: the first of its ids whose stream may be a loop's, `u32::MAX` for none. -/
def MarkIs (q : MarkP) (l v : Nat) : Prop :=
  (∃ i < q.ln l, v = q.y (q.fs l + i) ∧ LoopS q v ∧ ∀ j < i, ¬ LoopS q (q.y (q.fs l + j))) ∨
    v = 4294967295 ∧ ∀ j < q.ln l, ¬ LoopS q (q.y (q.fs l + j))

/-- **The loop's blocks and memory**, `M l` with `l` lists marked. -/
structure MarkH (c : Call) (bl : List Region) (q : MarkP) (M : Nat → DataMem → Prop) : Prop where
  lpB : 0 < q.L → (q.lp, 32 * q.lcap) ∈ bl
  hpB : 0 < q.n → (q.hp, 4 * q.hcap) ∈ bl
  ppB : 0 < q.S → (q.pp, 8 * q.pcap) ∈ bl
  spB : 0 < q.S → (q.sp, 40 * q.scap) ∈ bl
  hpNe : 0 < q.n → (q.lp, 32 * q.lcap) ≠ (q.hp, 4 * q.hcap)
  ppNe : 0 < q.S → (q.lp, 32 * q.lcap) ≠ (q.pp, 8 * q.pcap)
  spNe : 0 < q.S → (q.lp, 32 * q.lcap) ≠ (q.sp, 40 * q.scap)
  lLe : q.L ≤ q.lcap
  nLe : q.n ≤ q.hcap
  pLe : q.S ≤ q.pcap
  sLe : q.S ≤ q.scap
  lLt : 32 * q.lcap < 2 ^ 64
  hLt : 4 * q.hcap < 2 ^ 64
  SLt : q.S < 2 ^ 32
  room : ∀ l < q.L, q.fs l + q.ln l ≤ q.n
  held : ∀ l, HeldM c bl (M l)
  lst : ∀ l < q.L, ∀ i d, M i d → WordAt d (q.lp + BitVec.ofNat 64 (32 * l + 8)) 8 (q.ln l) ∧
    WordAt d (q.lp + BitVec.ofNat 64 (32 * l + 16)) 8 (q.fs l)
  ids : ∀ j < q.n, ∀ i d, M i d → WordAt d (q.hp + BitVec.ofNat 64 (4 * j)) 4 (q.y j) ∧
    (q.y j = 4294967295 ∨ q.y j < q.S)
  pop : ∀ s < q.S, q.ps s < 2 ^ 64 ∧ ∀ i d, M i d → WordAt d (q.pp + BitVec.ofNat 64 (8 * s)) 8 (q.ps s)
  ent : ∀ s < q.S, q.el s < 2 ^ 64 ∧ ∀ i d, M i d →
    WordAt d (q.sp + BitVec.ofNat 64 (40 * s + 16)) 8 (q.ep s).toNat ∧
      (q.ep s ≠ 0 → WordAt d (q.sp + BitVec.ofNat 64 (40 * s + 24)) 8 (q.el s))
  mark : ∀ l < q.L, ∀ v d d', MarkIs q l v → M l d → (∀ a, Held c bl a →
    ¬ InRange (q.lp + BitVec.ofNat 64 (32 * l + 24)) 4 a → d'.get? a = d.get? a) →
      WordAt d' (q.lp + BitVec.ofNat 64 (32 * l + 24)) 4 v → M (l + 1) d'

/-- The buffers' ghosts before the loop. -/
structure MarkB (q : MarkP) (g1 : Nat → BitVec 64) : Prop where
  g34 : g1 34 = q.lp
  g45 : g1 45 = BitVec.ofNat 64 q.L
  g57 : g1 57 = q.sp
  g58 : g1 58 = BitVec.ofNat 64 q.S
  g60 : g1 60 = q.pp
  g61 : g1 61 = BitVec.ofNat 64 q.S
  g66 : g1 66 = BitVec.ofNat 64 q.n
  g70 : g1 70 = q.hp

/-- **At 954**: list `l` at ghost 101. -/
structure LstG (q : MarkP) (g1 : Nat → BitVec 64) (l : Nat) (g : Nat → BitVec 64) : Prop where
  keep : ∀ i < 101, g i = g1 i
  g101 : g 101 = q.lp + BitVec.ofNat 64 (32 * l)
  lt : l < q.L

/-- **In list `l`, at its id `i`**: no id before may be a loop's. -/
structure ScanG (q : MarkP) (g1 : Nat → BitVec 64) (l i : Nat) (g : Nat → BitVec 64) : Prop
    extends LstG q g1 l g where
  g102 : g 102 = q.hp + BitVec.ofNat 64 (4 * q.fs l)
  g103 : g 103 = BitVec.ofNat 64 (4 * i)
  g104 : g 104 = BitVec.ofNat 64 (4 * q.ln l)
  ilt : i < q.ln l
  no : ∀ j < i, ¬ LoopS q (q.y (q.fs l + j))

/-- **After list `l`'s id `i`**: the end (993), the next list (954), or the list's next id (974). -/
def AfterId [Host] (k : Nat) (c : Call) (D : BitVec 64 → Prop) (g0 g1 : Nat → BitVec 64) (bl : List Region) (q : MarkP)
    (M : Nat → DataMem → Prop) (l i : Nat) (st' : MachineState) : Prop :=
  (l + 1 = q.L ∧ ∃ g', (∀ j < 101, g' j = g1 j) ∧ AtD k c D c993 (PAft c g0 bl (M q.L)) g' st') ∨
  (∃ g', LstG q g1 (l + 1) g' ∧ AtD k c D c954 (PAft c g0 bl (M (l + 1))) g' st') ∨
  ∃ g', ScanG q g1 l (i + 1) g' ∧ g' 105 = q.hp + BitVec.ofNat 64 (4 * (q.fs l + (i + 1))) ∧
    AtD k c D c974 (PAft c g0 bl (M l)) g' st'

/-! ## The conditions and the edges' ghosts -/

/-- The last list. -/
def lastS : SBool := .cmp .eq .W64 (.bin .add .W64 (.lit 32) (.var 101)) evEnd

/-- The list's last id. -/
def idEndS : SBool := .cmp .eq .W64 (.var 104) (.bin .add .W64 (.lit 4) (.var 103))

/-- The end of the list's ids in `hint_streams`. -/
def sumS : Sym := .bin .add .W64 (.load 12 8 8) (.load 12 16 8)

/-- `a ≤ b`, as `jbe` tests it. -/
def leS (a b : Sym) : SBool := .or (.cmp .ult .W64 a b) (.cmp .eq .W64 a b)

def σL : List (Nat × Sym) := [(101, .bin .add .W64 (.lit 32) (.var 101))]

def σI : List (Nat × Sym) :=
  [(102, .bin .add .W64 (.var 70) (.bin .mul .W64 (.load 12 16 8) (.lit 4))), (103, .lit 0),
    (104, .bin .shl .W64 (.load 12 8 8) (.lit 2)),
    (105, .bin .add .W64 (.bin .add .W64 (.var 70) (.bin .mul .W64 (.load 12 16 8) (.lit 4))) (.lit 0))]

def σJ : List (Nat × Sym) :=
  [(103, .bin .add .W64 (.lit 4) (.var 103)), (105, .bin .add .W64 (.var 102) (.bin .add .W64 (.lit 4) (.var 103)))]

def σU : List (Nat × Sym) :=
  [(106, .load 13 0 4), (107, .bin .add .W64 (.var 60) (.bin .mul .W64 (.load 13 0 4) (.lit 8)))]

def σT : List (Nat × Sym) :=
  [(109, .bin .add .W64 (.var 106) (.bin .mul .W64 (.var 106) (.lit 4))),
    (108, .bin .add .W64 (.var 57) (.bin .mul .W64 (.bin .add .W64 (.var 106) (.bin .mul .W64 (.var 106) (.lit 4)))
      (.lit 8)))]

/-- The frame, and a list's mark. -/
def limMk : List (Nat × Nat × Nat) := lim0 ++ [(12, 24, 28)]

end

public section

section
variable [Kraken.Labels] {E : Env}

theorem leS_eval {a b : Sym} {x y : Nat} (ha : a.eval E = BitVec.ofNat 64 x) (hb : b.eval E = BitVec.ofNat 64 y)
    (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : (leS a b).eval E = decide (x ≤ y) := by
  simp only [leS, SBool.eval, CmpOp.apply, low_W64]
  rw [ha, hb, Bool.eq_iff_iff, Bool.or_eq_true, beq_iff_eq, decide_eq_true_iff]
  unfold BitVec.ult
  rw [decide_eq_true_iff, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with h | h
    · exact Nat.le_of_lt h
    · exact Nat.le_of_eq (ofNat_eq hx hy h)
  · rcases Nat.lt_or_eq_of_le h with h | h
    · exact .inl h
    · exact .inr (by rw [h])

theorem eqS_eval {a b : Sym} {x y : Nat} (ha : a.eval E = BitVec.ofNat 64 x) (hb : b.eval E = BitVec.ofNat 64 y)
    (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : (SBool.cmp .eq .W64 a b).eval E = decide (x = y) := by
  simp only [SBool.eval, CmpOp.apply, low_W64]
  rw [ha, hb, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  exact ⟨ofNat_eq hx hy, fun h ↦ by rw [h]⟩

/-- A sum below `2 ^ 64` has no carry. -/
theorem addC_eval {a b : Sym} {x y : Nat} (ha : a.eval E = BitVec.ofNat 64 x) (hb : b.eval E = BitVec.ofNat 64 y)
    (hxy : x + y < 2 ^ 64) : (SBool.cmp .addC .W64 a b).eval E = false := by
  simp only [SBool.eval, CmpOp.apply, low_W64]
  rw [ha, hb, ← BitVec.ofNat_add]
  simp only [BitVec.unsigned, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hxy, Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show y < 2 ^ 64 by omega)]
  simp

theorem add_eval {a b : Sym} {x y : Nat} (ha : a.eval E = BitVec.ofNat 64 x) (hb : b.eval E = BitVec.ofNat 64 y) :
    (Sym.bin .add .W64 a b).eval E = BitVec.ofNat 64 (x + y) := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [ha, hb, ← BitVec.ofNat_add]

/-- `p + x * m`, as an index is scaled. -/
theorem idx_eval {j x m : Nat} {p : BitVec 64} {a : Sym} (hp : E.vars j = p) (ha : a.eval E = BitVec.ofNat 64 x) :
    (Sym.bin .add .W64 (.var j) (.bin .mul .W64 a (.lit m))).eval E = p + BitVec.ofNat 64 (m * x) := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [ha, hp, ← BitVec.ofNat_mul, Nat.mul_comm]

/-- A word of a window, loaded. -/
theorem loadR {r o n v : Nat} {a : BitVec 64} (hb : E.base r = a) (hw : WordAt E.mem0 (a + BitVec.ofNat 64 o) n v) :
    (Sym.load r o n).eval E = BitVec.ofNat 64 v := by
  show E.load r o n = _
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hb]
  exact congrArg _ hw.2

/-- The window at region 12 is ghost `w`'s. -/
theorem al_win {w n : Nat} (h : E.regions[12]? = some (E.vars w, n)) :
    ∀ q ∈ [((Sym.var w), 12, (0 : Int))], q.1.eval E = E.base q.2.1 + BitVec.ofInt 64 q.2.2 := fun q hq ↦ by
  obtain rfl := List.mem_singleton.mp hq
  show E.vars w = E.base 12 + BitVec.ofInt 64 0
  rw [Env.base_eq h]
  exact (BitVec.add_zero _).symm

/-- Both windows' aliases. -/
theorem al_two {w n : Nat} (h : E.regions[12]? = some (E.vars w, n)) {a b : Sym}
    (hab : a.eval E + b.eval E = E.base 13) :
    ∀ q ∈ [((Sym.var w), 12, (0 : Int))] ++ both a b 13, q.1.eval E = E.base q.2.1 + BitVec.ofInt 64 q.2.2 :=
  fun q hq ↦ (List.mem_append.mp hq).elim (al_win h q) (both_ok hab q)

variable {q : MarkP} {l i : Nat}

/-- The test for the last list. -/
theorem last_eval (h101 : E.vars 101 = q.lp + BitVec.ofNat 64 (32 * l)) (h45 : E.vars 45 = BitVec.ofNat 64 q.L)
    (h34 : E.vars 34 = q.lp) (hl : l < q.L) (hL : 32 * q.L < 2 ^ 64) : lastS.eval E = decide (l + 1 = q.L) := by
  have h1 : lastS.eval E = (low .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 32) (E.vars 101)) ==
      low .W64 (BinOp.apply .add .W64 (BinOp.apply .shl .W64 (E.vars 45) (BitVec.ofNat 64 5)) (E.vars 34))) := rfl
  rw [h1, h101, h45, h34, shl5_apply hL]
  simp only [BinOp.apply, low_W64, ext_W64]
  have e1 : BitVec.ofNat 64 32 + (q.lp + BitVec.ofNat 64 (32 * l)) = q.lp + BitVec.ofNat 64 (32 * (l + 1)) := by
    rw [← BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 32) q.lp, BitVec.add_assoc, ← BitVec.ofNat_add,
      show 32 + 32 * l = 32 * (l + 1) by omega]
  rw [e1, BitVec.add_comm (BitVec.ofNat 64 (32 * q.L)) q.lp, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have h2 := ofNat_eq (show 32 * (l + 1) < 2 ^ 64 by omega) hL ((BitVec.add_right_inj q.lp).mp h)
  clear h
  omega

/-- The test for a list's last id. -/
theorem idEnd_eval {m : Nat} (h103 : E.vars 103 = BitVec.ofNat 64 (4 * i)) (h104 : E.vars 104 = BitVec.ofNat 64 (4 * m))
    (hi : i < m) (hm : 4 * m < 2 ^ 64) : idEndS.eval E = decide (i + 1 = m) := by
  have h1 := eqS_eval (E := E) (a := .var 104) (b := .bin .add .W64 (.lit 4) (.var 103)) (x := 4 * m) (y := 4 + 4 * i)
    h104 (add_eval (a := .lit 4) (b := .var 103) (x := 4) (y := 4 * i) rfl h103) hm (by omega)
  exact h1.trans (decide_eq_decide.mpr (by omega))

end

variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop} {bl : List Region} {g0 g g1 : Nat → BitVec 64}
  {st : MachineState} {q : MarkP} {l i s v : Nat} {M : Nat → DataMem → Prop}
  {P : (Nat → BitVec 64) → MachineData → Prop}

omit [Host] in
/-- A mark is a `u32`. -/
theorem MarkIs.lt [Kraken.Labels] (H : MarkH c bl q M) (hl : l < q.L) {d : DataMem} {i0 : Nat} (hd : M i0 d)
    (h : MarkIs q l v) : v < 2 ^ 32 := by
  rcases h with ⟨i, hi, rfl, hs, -⟩ | ⟨rfl, -⟩
  · have hr := H.room l hl
    have hS := H.SLt
    rcases (H.ids (q.fs l + i) (by omega) i0 d hd).2 with h | h
    · exact absurd h hs.1
    · omega
  · decide

/-- **What the write of list `l`'s mark leaves**, from any cut with the list at region 12: the facts for `l + 1`
lists. -/
theorem mark_mem (he : Entry c) (H : MarkH c bl q M) {A : Cut2} {mA : List (Nat × Nat)}
    (hrsA : A.rs = rs2 ++ (101, 32) :: mA) {S : SState} (hin : writesWithin S limMk = true) {e : Sym}
    (hwr : ∀ i < 4, findWrite 12 (24 + i) S.mem = some (e, i)) (hG : LstG q g1 l g)
    (hv : (e.eval (A.envAt k g st.data)).toNat = v) (hmk : MarkIs q l v) (hA : AtD k c D A P g st)
    (hP : PAft c g0 bl (M l) g st.data) {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data) :
    st'.data.df = false ∧ (∃ σ1, c.fr.RtNow σ1 bl st'.data) ∧ M (l + 1) st'.data.dmem := by
  have hrs : A.rs = baseRs ++ ([(52, 32), (156, 16)] ++ (101, 32) :: mA) := hrsA.trans (List.append_assoc _ _ _)
  have hlt := hG.lt
  have hlc := H.lLe
  have hreg : (A.envAt k g st.data).regions[12]? = some (g 101, 32) := by
    show (A.regions g)[12]? = _
    rw [Cut.regions_get, hrsA]
    rfl
  obtain ⟨σ', hrt⟩ := hP.rt
  have hs := slot_heap hrt (H.lpB (Nat.zero_lt_of_lt hlt)) (o := 32 * l)
    (n := 32) (show 32 * l + 32 ≤ 32 * q.lcap by omega) (by decide)
  have w1 : NoWrap (g 101) 32 := by rw [hG.g101]; exact hs.1
  have hvl := MarkIs.lt H hlt hP.mem hmk
  refine ⟨hm.df.trans hP.df, ⟨σ', rtNow_leaf hA hrt hm hin fun x hx b sz hb ↦ ?_⟩,
    H.mark l hlt v _ _ hmk hP.mem (fun a ha hout ↦ ?_) ?_⟩
  · rcases List.mem_append.mp hx with h | h
    · exact frame_writes he hrs hA hrt x h b sz hb
    · obtain rfl := List.mem_singleton.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hreg.symm.trans hb))
      refine ⟨by decide, ?_⟩
      rw [hG.g101]
      exact hs.2.2.2
  · refine hm.sameOutside_within hA.wf hin a fun h ↦ ?_
    rcases inLim_append.mp h with h | ⟨x, hx, b, sz, hb, h3, h4⟩
    · exact held_off he hrs hA hrt ha h
    · obtain rfl := List.mem_singleton.mp hx
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hreg.symm.trans hb))
      dsimp only at h3 h4
      obtain ⟨j, hj, rfl⟩ := addr_of_range (b := g 101) (a := a) (n := 32) (by omega) (by omega)
      rw [toNat_off w1 hj] at h3 h4
      refine hout ?_
      have e : g 101 + BitVec.ofNat 64 j = q.lp + BitVec.ofNat 64 (32 * l + 24) + BitVec.ofNat 64 (j - 24) := by
        rw [hG.g101, addr_add, addr_add, show 32 * l + 24 + (j - 24) = 32 * l + j by omega]
      rw [e]
      exact ProverX64V3Clmul.Hints.inRange_off0 (by omega)
  · have hw := wordAt_bytes (d := st'.data.dmem) (a := q.lp + BitVec.ofNat 64 (32 * l + 24))
      (x := e.eval (A.envAt k g st.data)) (n := 4) (by rw [hv]; exact hvl) fun j hj ↦ by
        have h := write_var_byte hm hreg (o := 24) (n := 4) (by decide) hwr hj
        rw [hG.g101, addr_add] at h
        rw [addr_add, Nat.add_assoc]
        exact h
    rwa [hv] at hw

/-- The bytes written after a mark: the frame's, and heap. -/
theorem mark_cov (H : MarkH c bl q M) {A B : Cut2} {mA mB : List (Nat × Nat)}
    (hrsA : A.rs = rs2 ++ (101, 32) :: mA) (hrsB : B.rs = rs2 ++ mB) (hdA : A.dirty = lim0) (hdB : B.dirty = lim0)
    (hG : LstG q g1 l g) {d d' : MachineData} (hP : PAft c g0 bl (M l) g d) {g' : Nat → BitVec 64} (h17 : g' 17 = g 17)
    (a : BitVec 64) (ha : InLim (A.envAt k g d) (A.dirty ++ limMk) a ∨ heap c g a ∨ D a) :
    InLim (B.envAt k g' d') B.dirty a ∨ heap c g' a ∨ D a := by
  have hrs : A.rs = baseRs ++ ([(52, 32), (156, 16)] ++ (101, 32) :: mA) := hrsA.trans (List.append_assoc _ _ _)
  have hrs' : B.rs = baseRs ++ ([(52, 32), (156, 16)] ++ mB) := hrsB.trans (List.append_assoc _ _ _)
  have hf := frame_covD (k := k) (c := c) (D := D) (A := A) (B := B) hrs hrs' hdA hdB h17 (d := d) (d' := d') a
  have hreg : (A.envAt k g d).regions[12]? = some (g 101, 32) := by
    show (A.regions g)[12]? = _
    rw [Cut.regions_get, hrsA]
    rfl
  have hlt := hG.lt
  have hlc := H.lLe
  obtain ⟨σ', hrt⟩ := hP.rt
  have hs := slot_heap hrt (H.lpB (Nat.zero_lt_of_lt hlt)) (o := 32 * l)
    (n := 32) (show 32 * l + 32 ≤ 32 * q.lcap by omega) (by decide)
  rcases ha with h | h
  · rcases inLim_append.mp h with h | h
    · exact hf (.inl (inLim_append.mpr (.inl h)))
    · rcases inLim_append.mp h with h | ⟨x, hx, b, sz, hb, h3, h4⟩
      · exact hf (.inl (inLim_append.mpr (.inr h)))
      · obtain rfl := List.mem_singleton.mp hx
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hreg.symm.trans hb))
        dsimp only at h3 h4
        obtain ⟨j, hj, rfl⟩ := addr_of_range (b := g 101) (a := a) (n := 32) (by omega) (by omega)
        refine .inr (.inl ?_)
        rw [hG.g101]
        exact hs.2.2.1 j hj
  · exact hf (.inr h)

/-- **The last list marked**: to 993. -/
theorem mark_last (he : Entry c) (H : MarkH c bl q M) {A : Cut2} {mA : List (Nat × Nat)}
    (hrsA : A.rs = rs2 ++ (101, 32) :: mA) (hdA : A.dirty = lim0) (hbA : A.bounds = frameAl) {S : SState}
    (hk : edgeOk2 [] A c993 12 S limMk = true) {e : Sym}
    (hwr : ∀ i < 4, findWrite 12 (24 + i) S.mem = some (e, i)) (hG : LstG q g1 l g)
    (hv : (e.eval (A.envAt k g st.data)).toNat = v) (hmk : MarkIs q l v) (hA : AtD k c D A P g st)
    (hP : PAft c g0 bl (M l) g st.data) (hlast : l + 1 = q.L) {st' : MachineState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + c993.i)) :
    ∃ g', (∀ j < 101, g' j = g1 j) ∧ AtD k c D c993 (PAft c g0 bl (M q.L)) g' st' := by
  obtain ⟨f1, f2, f3⟩ := mark_mem he H hrsA (edgeOk2_within hk) hwr hG hv hmk hA hP hm
  rw [hlast] at f3
  exact ⟨gOf [] (A.envAt k g st.data), fun j hj ↦ hG.keep j hj, At2.next hA hm hpc hk (fresh2_none (by decide))
    (fun x hx ↦ by cases hx)
    (frameAl_carry (A := A) (B := c993) (g := g) (d := st.data) (mB := []) hrsA rfl rfl rfl
      fun x hx ↦ hA.m.bounds x.1 x.2 (show x ∈ A.bounds by rw [hbA]; exact hx))
    (mark_cov H (B := c993) (mB := []) hrsA rfl hdA rfl hG hP rfl)
    { df := f1
      ghosts := fun j hj ↦ hP.ghosts j hj
      rt := f2
      mem := f3 }⟩

/-- **A list marked, another left**: to 954 on it. -/
theorem mark_more (he : Entry c) (hl : EoLabs c) (H : MarkH c bl q M) {A : Cut2} {mA : List (Nat × Nat)}
    (hrsA : A.rs = rs2 ++ (101, 32) :: mA) (hlb : A.labels = labels2) (hdA : A.dirty = lim0) (hbA : A.bounds = frameAl)
    {S : SState} (hk : edgeOk2 σL A c954 12 S limMk = true) {e : Sym}
    (hwr : ∀ i < 4, findWrite 12 (24 + i) S.mem = some (e, i)) (hG : LstG q g1 l g)
    (hv : (e.eval (A.envAt k g st.data)).toNat = v) (hmk : MarkIs q l v) (hA : AtD k c D A P g st)
    (hP : PAft c g0 bl (M l) g st.data) (hmore : l + 1 < q.L) {st' : MachineState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + c954.i)) :
    ∃ g', LstG q g1 (l + 1) g' ∧ AtD k c D c954 (PAft c g0 bl (M (l + 1))) g' st' := by
  obtain ⟨f1, ⟨σ1, hrt1⟩, f3⟩ := mark_mem he H hrsA (edgeOk2_within hk) hwr hG hv hmk hA hP hm
  have hoff : ∀ j, j ≠ 101 → gOf σL (A.envAt k g st.data) j = g j := fun j hj ↦ gOf_off (by
    rw [σL, List.lookup_cons, beq_eq_false_iff_ne.mpr hj]
    rfl)
  have h101 : gOf σL (A.envAt k g st.data) 101 = q.lp + BitVec.ofNat 64 (32 * (l + 1)) := by
    refine (gOf_at rfl).trans ?_
    show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (g 101) = _
    rw [hG.g101]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 32) q.lp, BitVec.add_assoc, ← BitVec.ofNat_add,
      show 32 + 32 * l = 32 * (l + 1) by omega]
  have hlc := H.lLe
  have hs := slot_heap hrt1 (H.lpB (Nat.zero_lt_of_lt hmore)) (o := 32 * (l + 1))
    (n := 32) (show 32 * (l + 1) + 32 ≤ 32 * q.lcap by omega)
    (by decide)
  have w1 : NoWrap (gOf σL (A.envAt k g st.data) 101) 32 := by rw [h101]; exact hs.1
  have w2 : Mapped st'.data.dmem (gOf σL (A.envAt k g st.data) 101) 32 := by rw [h101]; exact hs.2.1
  have w3 : ∀ j < 32, c.fr.Heapish (gOf σL (A.envAt k g st.data) 101 + BitVec.ofNat 64 j) := by
    rw [h101]; exact hs.2.2.1
  exact ⟨_, { keep := fun j hj ↦ (hoff j (by omega)).trans (hG.keep j hj), g101 := h101, lt := hmore },
    At2.next hA hm hpc hk
      (fresh_blk he hl (A := A) (B := c954) hrsA hlb hA (w := 101) (n := 32) rfl rfl (rs2_gOf (by decide)) (by decide)
        w1 w2 w3)
      (al_win (E := c954.envAt k (gOf σL (A.envAt k g st.data)) st'.data) (w := 101) (n := 32) rfl)
      (frameAl_carry (A := A) (B := c954) (g := g) (d := st.data) (mB := [(101, 32)]) hrsA rfl (hoff 17 (by decide))
        (hoff 156 (by decide)) fun x hx ↦ hA.m.bounds x.1 x.2 (show x ∈ A.bounds by rw [hbA]; exact hx))
      (mark_cov H (B := c954) (mB := [(101, 32)]) hrsA rfl hdA rfl hG hP (hoff 17 (by decide)))
      { df := f1
        ghosts := fun j hj ↦ (hoff j (by omega)).trans (hP.ghosts j hj)
        rt := ⟨σ1, hrt1⟩
        mem := f3 }⟩

/-- **The windows of a cut inside a list**: the list (region 12) and `m` bytes of another block (region 13). -/
theorem fresh_scan (he : Entry c) (hl : EoLabs c) (H : MarkH c bl q M) {A B : Cut2} {mA : List (Nat × Nat)}
    (hrsA : A.rs = rs2 ++ mA) (hlb : A.labels = labels2) (hA : AtD k c D A P g st) {w m : Nat}
    (hrsB : B.rs = rs2 ++ [(101, 32), (w, m)]) (hborn : B.born = [12, 13]) {g' : Nat → BitVec 64}
    (hg : ∀ x ∈ rs2, g' x.1 = g x.1) {d : MachineData} {σ' : RtState} (hrt : c.fr.RtNow σ' bl d) (hlt : l < q.L)
    (h101 : g' 101 = q.lp + BitVec.ofNat 64 (32 * l)) {X : Region} (hX : X ∈ bl) (hne : (q.lp, 32 * q.lcap) ≠ X)
    {o : Nat}
    (hw : g' w = X.1 + BitVec.ofNat 64 o) (hle : o + m ≤ X.2) (hm : 0 < m) : Fresh2 c.m0 d c.fr.Out B g' 12 := by
  have hlc := H.lLe
  obtain ⟨a1, a2, a3, -⟩ := slot_heap hrt (H.lpB (Nat.zero_lt_of_lt hlt)) (o := 32 * l) (n := 32)
    (show 32 * l + 32 ≤ 32 * q.lcap by omega)
    (by decide)
  obtain ⟨b1, b2, b3, -⟩ := slot_heap hrt hX (o := o) (n := m) hle hm
  have hap := blocks_apart hrt (H.lpB (Nat.zero_lt_of_lt hlt)) hX hne
  have n1 := (hrt.handed _ (H.lpB (Nat.zero_lt_of_lt hlt))).2.1
  have n2 := (hrt.handed _ hX).2.1
  rw [← hw] at b1 b2 b3
  refine fresh_twoW he hl (A := A) (B := B) hrsA hlb hA hrsB hborn hg (by decide) hm ?_
    ⟨by rw [h101]; exact a1, by rw [h101]; exact a2, by rw [h101]; exact a3⟩ ⟨b1, b2, b3⟩
  rw [h101, hw]
  unfold NoWrap at n1 n2
  unfold Apart at hap ⊢
  dsimp only at n1 hap
  rw [toNat_add_ofNat q.lp (32 * l) (by omega), toNat_add_ofNat X.1 o (by omega)]
  omega

/-- **An id passed over, another left in the list**: to 974 on it. -/
theorem scan_next (he : Entry c) (hl : EoLabs c) (H : MarkH c bl q M) {A : Cut2} {mA : List (Nat × Nat)}
    (hrsA : A.rs = rs2 ++ mA) (hlb : A.labels = labels2) (hdA : A.dirty = lim0) (hbA : A.bounds = frameAl)
    {S : SState} (hk : edgeOk2 σJ A c974 12 S lim0 = true) (hG : ScanG q g1 l i g)
    (hno : ¬ LoopS q (q.y (q.fs l + i))) (hA : AtD k c D A P g st) (hP : PAft c g0 bl (M l) g st.data)
    (hmore : i + 1 < q.ln l) {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + c974.i)) :
    ∃ g', ScanG q g1 l (i + 1) g' ∧ g' 105 = q.hp + BitVec.ofNat 64 (4 * (q.fs l + (i + 1))) ∧
      AtD k c D c974 (PAft c g0 bl (M l)) g' st' := by
  have hoff : ∀ j, j ≠ 103 → j ≠ 105 → gOf σJ (A.envAt k g st.data) j = g j := fun j h1 h2 ↦ gOf_off (by
    rw [σJ, List.lookup_cons, beq_eq_false_iff_ne.mpr h1, List.lookup_cons, beq_eq_false_iff_ne.mpr h2]
    rfl)
  have h103' : (Sym.bin .add .W64 (.lit 4) (.var 103)).eval (A.envAt k g st.data) = BitVec.ofNat 64 (4 * (i + 1)) :=
    (add_eval (E := A.envAt k g st.data) (a := .lit 4) (b := .var 103) (x := 4) (y := 4 * i) rfl hG.g103).trans
      (by rw [show 4 + 4 * i = 4 * (i + 1) by omega])
  have h103 : gOf σJ (A.envAt k g st.data) 103 = BitVec.ofNat 64 (4 * (i + 1)) := (gOf_at rfl).trans h103'
  have h105 : gOf σJ (A.envAt k g st.data) 105 = q.hp + BitVec.ofNat 64 (4 * (q.fs l + (i + 1))) := by
    refine (gOf_at rfl).trans ?_
    show BinOp.apply .add .W64 (g 102) ((Sym.bin .add .W64 (.lit 4) (.var 103)).eval (A.envAt k g st.data)) = _
    rw [h103', hG.g102]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [addr_add, ← Nat.mul_add]
  have hroom := H.room l hG.lt
  have hn := H.nLe
  have hnpos : 0 < q.n := by omega
  have hB := edge_D he (A := A) (B := c974) (mB := [(101, 32), (105, 4)]) hrsA rfl hdA rfl hbA rfl (σ := σJ) (by decide)
    hk
    hA hP (H.held l) hm hpc
    (fun hL _ ↦ by
      obtain ⟨σ1, hrt⟩ := hL.rt
      exact fresh_scan he hl H (A := A) (B := c974) hrsA hlb hA (w := 105) (m := 4) rfl rfl (rs2_gOf (by decide))
        hrt hG.lt
        ((hoff 101 (by decide) (by decide)).trans hG.g101) (H.hpB hnpos) (H.hpNe hnpos) h105
        (show 4 * (q.fs l + (i + 1)) + 4 ≤ 4 * q.hcap by omega) (by decide))
    (al_two (E := c974.envAt k (gOf σJ (A.envAt k g st.data)) st'.data) (w := 101) (n := 32) rfl (by
      show gOf σJ (A.envAt k g st.data) 102 + gOf σJ (A.envAt k g st.data) 103 = _
      rw [hoff 102 (by decide) (by decide), h103, hG.g102, addr_add, ← Nat.mul_add, ← h105]
      exact (Env.base_eq rfl).symm))
  exact ⟨_,
    { keep := fun j hj ↦ (hoff j (by omega) (by omega)).trans (hG.keep j hj)
      g101 := (hoff 101 (by decide) (by decide)).trans hG.g101
      lt := hG.lt
      g102 := (hoff 102 (by decide) (by decide)).trans hG.g102
      g103 := h103
      g104 := (hoff 104 (by decide) (by decide)).trans hG.g104
      ilt := hmore
      no := fun j hj ↦ by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
        · exact hG.no j h
        · exact hno }, h105, hB⟩

omit [Host] in
/-- A list whose ids are all passed over has no mark. -/
theorem no_mark (hG : ScanG q g1 l i g) (hno : ¬ LoopS q (q.y (q.fs l + i))) (hend : i + 1 = q.ln l) :
    MarkIs q l 4294967295 :=
  .inr ⟨rfl, fun j hj ↦ by
    rcases Nat.lt_or_eq_of_le (show j ≤ i by omega) with h | rfl
    · exact hG.no j h
    · exact hno⟩

/-- The tests at a list's end, at a cut inside it. -/
theorem scan_conds (H : MarkH c bl q M) (hB : MarkB q g1) (hG : ScanG q g1 l i g) {A : Cut2} {d : MachineData} :
    lastS.eval (A.envAt k g d) = decide (l + 1 = q.L) ∧ idEndS.eval (A.envAt k g d) = decide (i + 1 = q.ln l) := by
  have h1 := H.lLe
  have h2 := H.lLt
  have h3 := H.room l hG.lt
  have h4 := H.nLe
  have h5 := H.hLt
  exact ⟨last_eval hG.g101 ((hG.keep 45 (by decide)).trans hB.g45) ((hG.keep 34 (by decide)).trans hB.g34) hG.lt
    (by omega), idEnd_eval hG.g103 hG.g104 hG.ilt (by omega)⟩

/-- **954's step**: a list with no id is marked `u32::MAX`; else to its first id (974). -/
theorem c954_step (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (H : MarkH c bl q M) (hB : MarkB q g1)
    (hG : LstG q g1 l g) (hA : AtD k c D c954 (PAft c g0 bl (M l)) g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (l + 1 = q.L ∧ ∃ g', (∀ j < 101, g' j = g1 j) ∧ AtD k c D c993 (PAft c g0 bl (M q.L)) g' st') ∨
      (∃ g', LstG q g1 (l + 1) g' ∧ AtD k c D c954 (PAft c g0 bl (M (l + 1))) g' st') ∨
      ∃ g', ScanG q g1 l 0 g' ∧ g' 105 = q.hp + BitVec.ofNat 64 (4 * (q.fs l + 0)) ∧
        AtD k c D c974 (PAft c g0 bl (M l)) g' st') st := by
  have hP : PAft c g0 bl (M l) g st.data := hA.p
  obtain ⟨k0, k1, k2⟩ := ok_c954F
  obtain ⟨m0, -, -, -, -⟩ := mark_memF
  have h1 := H.lLe
  have h2 := H.lLt
  have h3 := H.room l hG.lt
  have h4 := H.nLe
  have h5 := H.hLt
  obtain ⟨w1, w2⟩ := H.lst l hG.lt l _ hP.mem
  have b12 : (c954.envAt k g st.data).base 12 = q.lp + BitVec.ofNat 64 (32 * l) :=
    (Env.base_eq (show (c954.envAt k g st.data).regions[12]? = some (g 101, 32) from rfl)).trans hG.g101
  have l8 : (Sym.load 12 8 8).eval (c954.envAt k g st.data) = BitVec.ofNat 64 (q.ln l) :=
    loadR b12 (by rw [addr_add]; exact w1)
  have l16 : (Sym.load 12 16 8).eval (c954.envAt k g st.data) = BitVec.ofNat 64 (q.fs l) :=
    loadR b12 (by rw [addr_add]; exact w2)
  have hsum : sumS.eval (c954.envAt k g st.data) = BitVec.ofNat 64 (q.ln l + q.fs l) := add_eval l8 l16
  have h66 : (Sym.var 66).eval (c954.envAt k g st.data) = BitVec.ofNat 64 q.n :=
    (hG.keep 66 (by decide)).trans hB.g66
  have hcar := addC_eval l8 l16 (by omega)
  have hle := leS_eval hsum h66 (by omega) (by omega)
  have hemp : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 12 8 8) (.load 12 8 8)) (.lit 0)).eval
      (c954.envAt k g st.data) = decide (q.ln l = 0) := by
    refine eqS_eval (x := q.ln l) (y := 0) ?_ rfl (by omega) (by decide)
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
    exact l8
  have hlst : lastS.eval (c954.envAt k g st.data) = decide (l + 1 = q.L) :=
    last_eval hG.g101 ((hG.keep 45 (by decide)).trans hB.g45) ((hG.keep 34 (by decide)).trans hB.g34) hG.lt (by omega)
  have none : q.ln l = 0 → MarkIs q l 4294967295 := fun h ↦ .inr ⟨rfl, fun j hj ↦ absurd hj (by omega)⟩
  refine At2.walk hp hA wk954 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ ↦ absurd (hcar.symm.trans hc.1) (by decide), fun st' ⟨_, hc, _⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `hint_streams[first..first + len]`'s panic: dead
    exfalso
    have h : (!(leS sumS (.var 66)).eval (c954.envAt k g st.data)) = true := (Bool.not_or _ _).trans hc.1
    rw [hle, decide_eq_true (show q.ln l + q.fs l ≤ q.n by omega)] at h
    cases h
  · have hlast := of_decide_eq_true (hlst.symm.trans hc.1)
    exact .done _ (.inl ⟨hlast, mark_last he H (A := c954) (mA := []) rfl rfl rfl k0 m0 hG (v := 4294967295) rfl
      (none (of_decide_eq_true (hemp.symm.trans hc.2.1))) hA hP hlast hm hpc⟩)
  · have hlast := of_decide_eq_false (hlst.symm.trans hc.1)
    exact .done _ (.inr (.inl (mark_more he hl H (A := c954) (mA := []) rfl rfl rfl rfl k1 m0 hG (v := 4294967295) rfl
      (none (of_decide_eq_true (hemp.symm.trans hc.2.1))) hA hP (by have := hG.lt; omega) hm hpc)))
  · -- the first id
    have hne := of_decide_eq_false (hemp.symm.trans hc.1)
    have hnpos : 0 < q.n := by omega
    have hoff : ∀ j < 102, gOf σI (c954.envAt k g st.data) j = g j := fun j hj ↦ gOf_below (n := 102) (by decide) hj
    have h70 : (c954.envAt k g st.data).vars 70 = q.hp := (hG.keep 70 (by decide)).trans hB.g70
    have hx := idx_eval (E := c954.envAt k g st.data) (j := 70) (m := 4) h70 l16
    have h102 : gOf σI (c954.envAt k g st.data) 102 = q.hp + BitVec.ofNat 64 (4 * q.fs l) := hx
    have h105 : gOf σI (c954.envAt k g st.data) 105 = q.hp + BitVec.ofNat 64 (4 * (q.fs l + 0)) := by
      show BinOp.apply .add .W64 ((Sym.bin .add .W64 (.var 70) (.bin .mul .W64 (.load 12 16 8) (.lit 4))).eval
        (c954.envAt k g st.data)) (BitVec.ofNat 64 0) = _
      rw [hx]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact BitVec.add_zero _
    have h104 : gOf σI (c954.envAt k g st.data) 104 = BitVec.ofNat 64 (4 * q.ln l) := by
      show BinOp.apply .shl .W64 ((Sym.load 12 8 8).eval (c954.envAt k g st.data)) (BitVec.ofNat 64 2) = _
      rw [l8]
      exact shl2 (by omega)
    have hD := edge_D he (A := c954) (B := c974) (mA := [(101, 32)]) (mB := [(101, 32), (105, 4)])
      rfl rfl rfl rfl rfl rfl
      (σ := σI) (by decide) k2 hA hP (H.held l) hm hpc
      (fun hL _ ↦ by
        obtain ⟨σ1, hrt⟩ := hL.rt
        exact fresh_scan he hl H (A := c954) (B := c974) (mA := [(101, 32)]) rfl rfl hA (w := 105) (m := 4) rfl rfl
          (rs2_gOf (by decide)) hrt hG.lt ((hoff 101 (by decide)).trans hG.g101) (H.hpB hnpos) (H.hpNe hnpos) h105
          (show 4 * (q.fs l + 0) + 4 ≤ 4 * q.hcap by omega) (by decide))
      (al_two (E := c974.envAt k (gOf σI (c954.envAt k g st.data)) st'.data) (w := 101) (n := 32) rfl (by
        show gOf σI (c954.envAt k g st.data) 102 + BitVec.ofNat 64 0 = _
        rw [h102]
        refine (BitVec.add_zero _).trans ?_
        exact (h105.symm.trans (Env.base_eq (env := c974.envAt k (gOf σI (c954.envAt k g st.data)) st'.data) (r := 13)
          (n := 4) rfl).symm)))
    exact .done _ (.inr (.inr ⟨_,
      { keep := fun j hj ↦ (hoff j (by omega)).trans (hG.keep j hj)
        g101 := (hoff 101 (by decide)).trans hG.g101
        lt := hG.lt
        g102 := h102
        g103 := rfl
        g104 := h104
        ilt := Nat.pos_of_ne_zero hne
        no := fun j hj ↦ absurd hj (Nat.not_lt_zero _) }, h105, hD⟩))

/-- **980's ghosts**: the id is stream `s`, its pops' word at ghost 107. -/
structure StrmG (q : MarkP) (g1 : Nat → BitVec 64) (l i s : Nat) (g : Nat → BitVec 64) : Prop
    extends ScanG q g1 l i g where
  id : q.y (q.fs l + i) = s
  sLt : s < q.S
  sNe : s ≠ 4294967295
  g106 : g 106 = BitVec.ofNat 64 s

/-- **974's step**: no stream, past the id; else to its stream's pops (980). -/
theorem c974_step (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (H : MarkH c bl q M) (hB : MarkB q g1)
    (hG : ScanG q g1 l i g) (h105 : g 105 = q.hp + BitVec.ofNat 64 (4 * (q.fs l + i)))
    (hA : AtD k c D c974 (PAft c g0 bl (M l)) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AfterId k c D g0 g1 bl q M l i st' ∨
      ∃ s g', StrmG q g1 l i s g' ∧ g' 107 = q.pp + BitVec.ofNat 64 (8 * s) ∧
        AtD k c D c980 (PAft c g0 bl (M l)) g' st') st := by
  have hP : PAft c g0 bl (M l) g st.data := hA.p
  obtain ⟨k0, k1, k2, k3⟩ := ok_c974F
  obtain ⟨-, m0, -, -, -⟩ := mark_memF
  obtain ⟨hlst, hid⟩ := scan_conds (k := k) H hB hG (A := c974) (d := st.data)
  have h3 := H.room l hG.lt
  have hi := hG.ilt
  have hS := H.SLt
  obtain ⟨w1, hy⟩ := H.ids (q.fs l + i) (by omega) l _ hP.mem
  have b13 : (c974.envAt k g st.data).base 13 = q.hp + BitVec.ofNat 64 (4 * (q.fs l + i)) :=
    (Env.base_eq (show (c974.envAt k g st.data).regions[13]? = some (g 105, 4) from rfl)).trans h105
  have ld : (Sym.load 13 0 4).eval (c974.envAt k g st.data) = BitVec.ofNat 64 (q.y (q.fs l + i)) :=
    loadR b13 (by rw [BitVec.add_zero]; exact w1)
  have hyl : q.y (q.fs l + i) < 2 ^ 64 := by omega
  have hno := eqS_eval (b := .lit 4294967295) (y := 4294967295) ld rfl hyl (by decide)
  have h61 : (Sym.var 61).eval (c974.envAt k g st.data) = BitVec.ofNat 64 q.S :=
    (hG.keep 61 (by decide)).trans hB.g61
  have hle := leS_eval h61 ld (by omega) hyl
  have miss : (SBool.cmp .eq .W64 (.load 13 0 4) (.lit 4294967295)).eval (c974.envAt k g st.data) = true →
      ¬ LoopS q (q.y (q.fs l + i)) := fun h hs ↦ hs.1 (of_decide_eq_true (hno.symm.trans h))
  refine At2.walk hp hA wk974 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨_, hc, _⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have hlast := of_decide_eq_true (hlst.symm.trans hc.1)
    exact .done _ (.inl (.inl ⟨hlast, mark_last he H (A := c974) (mA := [(105, 4)]) rfl rfl rfl k0 m0 hG.toLstG
      (v := 4294967295) rfl (no_mark hG (miss hc.2.2.1) (of_decide_eq_true (hid.symm.trans hc.2.1))) hA hP hlast
      hm hpc⟩))
  · have hlast := of_decide_eq_false (hlst.symm.trans hc.1)
    exact .done _ (.inl (.inr (.inl (mark_more he hl H (A := c974) (mA := [(105, 4)]) rfl rfl rfl rfl k1 m0 hG.toLstG
      (v := 4294967295) rfl (no_mark hG (miss hc.2.2.1) (of_decide_eq_true (hid.symm.trans hc.2.1))) hA hP
      (by have := hG.lt; omega) hm hpc))))
  · have hend := of_decide_eq_false (hid.symm.trans hc.1)
    exact .done _ (.inl (.inr (.inr (scan_next he hl H (A := c974) (mA := [(101, 32), (105, 4)]) rfl rfl rfl rfl k2 hG
      (miss hc.2.1) hA hP (by omega) hm hpc))))
  · -- `pops[s]`'s panic: dead
    exfalso
    have hne := of_decide_eq_false (hno.symm.trans hc.2.1)
    have h := of_decide_eq_true (hle.symm.trans hc.1)
    omega
  · have hne := of_decide_eq_false (hno.symm.trans hc.2.1)
    have hlt : q.y (q.fs l + i) < q.S := hy.resolve_left hne
    have hpos : 0 < q.S := by omega
    have hpL := H.pLe
    have hoff : ∀ j < 106, gOf σU (c974.envAt k g st.data) j = g j := fun j hj ↦ gOf_below (n := 106) (by decide) hj
    have h60 : (c974.envAt k g st.data).vars 60 = q.pp := (hG.keep 60 (by decide)).trans hB.g60
    have h106 : gOf σU (c974.envAt k g st.data) 106 = BitVec.ofNat 64 (q.y (q.fs l + i)) := ld
    have h107 : gOf σU (c974.envAt k g st.data) 107 = q.pp + BitVec.ofNat 64 (8 * q.y (q.fs l + i)) :=
      idx_eval (E := c974.envAt k g st.data) (j := 60) (m := 8) h60 ld
    have hD := edge_D he (A := c974) (B := c980) (mA := [(101, 32), (105, 4)]) (mB := [(101, 32), (107, 8)])
      rfl rfl rfl rfl rfl rfl (σ := σU) (by decide) k3 hA hP (H.held l) hm hpc
      (fun hL _ ↦ by
        obtain ⟨σ1, hrt⟩ := hL.rt
        exact fresh_scan he hl H (A := c974) (B := c980) (mA := [(101, 32), (105, 4)]) rfl rfl hA (w := 107) (m := 8)
          rfl
          rfl (rs2_gOf (by decide)) hrt hG.lt ((hoff 101 (by decide)).trans hG.g101) (H.ppB hpos) (H.ppNe hpos) h107
          (show 8 * q.y (q.fs l + i) + 8 ≤ 8 * q.pcap by omega) (by decide))
      (al_two (E := c980.envAt k (gOf σU (c974.envAt k g st.data)) st'.data) (w := 101) (n := 32) rfl (by
        have h1 := idx_eval (E := c980.envAt k (gOf σU (c974.envAt k g st.data)) st'.data) (j := 60) (m := 8)
          (a := .var 106) ((hoff 60 (by decide)).trans h60) h106
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at h1 ⊢
        exact h1.trans (h107.symm.trans (Env.base_eq (env := c980.envAt k (gOf σU (c974.envAt k g st.data)) st'.data)
          (r := 13) (n := 8) rfl).symm)))
    exact .done _ (.inr ⟨_, _,
      { keep := fun j hj ↦ (hoff j (by omega)).trans (hG.keep j hj)
        g101 := (hoff 101 (by decide)).trans hG.g101
        lt := hG.lt
        g102 := (hoff 102 (by decide)).trans hG.g102
        g103 := (hoff 103 (by decide)).trans hG.g103
        g104 := (hoff 104 (by decide)).trans hG.g104
        ilt := hG.ilt
        no := hG.no
        id := rfl
        sLt := hlt
        sNe := hne
        g106 := h106 }, h107, hD⟩)

/-- **980's step**: not popped by one hint alone, past the id; else to its stream (987). -/
theorem c980_step (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (H : MarkH c bl q M) (hB : MarkB q g1)
    (hG : StrmG q g1 l i s g) (h107 : g 107 = q.pp + BitVec.ofNat 64 (8 * s))
    (hA : AtD k c D c980 (PAft c g0 bl (M l)) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AfterId k c D g0 g1 bl q M l i st' ∨
      ∃ g', StrmG q g1 l i s g' ∧ q.ps s = 1 ∧ g' 108 = q.sp + BitVec.ofNat 64 (40 * s) ∧
        AtD k c D c987 (PAft c g0 bl (M l)) g' st') st := by
  have hP : PAft c g0 bl (M l) g st.data := hA.p
  obtain ⟨k0, k1, k2, k3⟩ := ok_c980F
  obtain ⟨-, -, m0, -, -⟩ := mark_memF
  obtain ⟨hlst, hid⟩ := scan_conds (k := k) H hB hG.toScanG (A := c980) (d := st.data)
  have hS := H.SLt
  have hs := hG.sLt
  have hi := hG.ilt
  obtain ⟨hpl, hpw⟩ := H.pop s hs
  have b13 : (c980.envAt k g st.data).base 13 = q.pp + BitVec.ofNat 64 (8 * s) :=
    (Env.base_eq (show (c980.envAt k g st.data).regions[13]? = some (g 107, 8) from rfl)).trans h107
  have ld : (Sym.load 13 0 8).eval (c980.envAt k g st.data) = BitVec.ofNat 64 (q.ps s) :=
    loadR b13 (by rw [BitVec.add_zero]; exact hpw l _ hP.mem)
  have hone := eqS_eval (b := .lit 1) (y := 1) ld rfl hpl (by decide)
  have hnot : (SBool.not (.cmp .eq .W64 (.load 13 0 8) (.lit 1))).eval (c980.envAt k g st.data) =
      !decide (q.ps s = 1) := congrArg (!·) hone
  have h58 : (Sym.var 58).eval (c980.envAt k g st.data) = BitVec.ofNat 64 q.S :=
    (hG.keep 58 (by decide)).trans hB.g58
  have hle := leS_eval (a := .var 58) (b := .var 106) h58 hG.g106 (by omega) (by omega)
  have miss : (SBool.not (.cmp .eq .W64 (.load 13 0 8) (.lit 1))).eval (c980.envAt k g st.data) = true →
      ¬ LoopS q (q.y (q.fs l + i)) := fun h hs' ↦ by
    have h1 := hs'.2.1
    rw [hG.id] at h1
    have h2 := hnot.symm.trans h
    rw [decide_eq_true h1] at h2
    cases h2
  have hit : (SBool.not (.cmp .eq .W64 (.load 13 0 8) (.lit 1))).eval (c980.envAt k g st.data) = false →
      q.ps s = 1 := fun h ↦ by
    by_contra h1
    have h2 := hnot.symm.trans h
    rw [decide_eq_false h1] at h2
    cases h2
  refine At2.walk hp hA wk980 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨_, hc, _⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have hlast := of_decide_eq_true (hlst.symm.trans hc.1)
    exact .done _ (.inl (.inl ⟨hlast, mark_last he H (A := c980) (mA := [(107, 8)]) rfl rfl rfl k0 m0 hG.toLstG
      (v := 4294967295) rfl (no_mark hG.toScanG (miss hc.2.2.1) (of_decide_eq_true (hid.symm.trans hc.2.1))) hA hP hlast
      hm hpc⟩))
  · have hlast := of_decide_eq_false (hlst.symm.trans hc.1)
    exact .done _ (.inl (.inr (.inl (mark_more he hl H (A := c980) (mA := [(107, 8)]) rfl rfl rfl rfl k1 m0 hG.toLstG
      (v := 4294967295) rfl (no_mark hG.toScanG (miss hc.2.2.1) (of_decide_eq_true (hid.symm.trans hc.2.1))) hA hP
      (by have := hG.lt; omega) hm hpc))))
  · have hend := of_decide_eq_false (hid.symm.trans hc.1)
    exact .done _ (.inl (.inr (.inr (scan_next he hl H (A := c980) (mA := [(101, 32), (107, 8)]) rfl rfl rfl rfl k2
      hG.toScanG (miss hc.2.1) hA hP (by omega) hm hpc))))
  · -- `streams[s]`'s panic: dead
    exfalso
    have h := of_decide_eq_true (hle.symm.trans hc.1)
    omega
  · have h1 := hit hc.2.1
    have hsL := H.sLe
    have hpos : 0 < q.S := by omega
    have hoff : ∀ j < 108, gOf σT (c980.envAt k g st.data) j = g j := fun j hj ↦ gOf_below (n := 108) (by decide) hj
    have h57 : (c980.envAt k g st.data).vars 57 = q.sp := (hG.keep 57 (by decide)).trans hB.g57
    have h5 : (Sym.bin .add .W64 (.var 106) (.bin .mul .W64 (.var 106) (.lit 4))).eval (c980.envAt k g st.data) =
        BitVec.ofNat 64 (5 * s) := by
      refine (idx_eval (E := c980.envAt k g st.data) (j := 106) (m := 4) (a := .var 106) hG.g106 hG.g106).trans ?_
      rw [← BitVec.ofNat_add, show s + 4 * s = 5 * s by omega]
    have h109 : gOf σT (c980.envAt k g st.data) 109 = BitVec.ofNat 64 (5 * s) := h5
    have h108 : gOf σT (c980.envAt k g st.data) 108 = q.sp + BitVec.ofNat 64 (40 * s) :=
      (idx_eval (E := c980.envAt k g st.data) (j := 57) (m := 8) h57 h5).trans
        (by rw [show 8 * (5 * s) = 40 * s by omega])
    have hD := edge_D he (A := c980) (B := c987) (mA := [(101, 32), (107, 8)]) (mB := [(101, 32), (108, 40)])
      rfl rfl rfl rfl rfl rfl (σ := σT) (by decide) k3 hA hP (H.held l) hm hpc
      (fun hL _ ↦ by
        obtain ⟨σ1, hrt⟩ := hL.rt
        exact fresh_scan he hl H (A := c980) (B := c987) (mA := [(101, 32), (107, 8)]) rfl rfl hA (w := 108) (m := 40)
          rfl
          rfl (rs2_gOf (by decide)) hrt hG.lt ((hoff 101 (by decide)).trans hG.g101) (H.spB hpos) (H.spNe hpos) h108
          (show 40 * s + 40 ≤ 40 * q.scap by omega) (by decide))
      (al_two (E := c987.envAt k (gOf σT (c980.envAt k g st.data)) st'.data) (w := 101) (n := 32) rfl (by
        have h2 := idx_eval (E := c987.envAt k (gOf σT (c980.envAt k g st.data)) st'.data) (j := 57) (m := 8)
          (a := .var 109) ((hoff 57 (by decide)).trans h57) h109
        rw [show 8 * (5 * s) = 40 * s by omega] at h2
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at h2 ⊢
        exact h2.trans (h108.symm.trans (Env.base_eq (env := c987.envAt k (gOf σT (c980.envAt k g st.data)) st'.data)
          (r := 13) (n := 40) rfl).symm)))
    exact .done _ (.inr ⟨_,
      { keep := fun j hj ↦ (hoff j (by omega)).trans (hG.keep j hj)
        g101 := (hoff 101 (by decide)).trans hG.g101
        lt := hG.lt
        g102 := (hoff 102 (by decide)).trans hG.g102
        g103 := (hoff 103 (by decide)).trans hG.g103
        g104 := (hoff 104 (by decide)).trans hG.g104
        ilt := hG.ilt
        no := hG.no
        id := hG.id
        sLt := hG.sLt
        sNe := hG.sNe
        g106 := (hoff 106 (by decide)).trans hG.g106 }, h1, h108, hD⟩)

/-- **987's step**: more than 21 entries, the list marked with the stream; else past the id. -/
theorem c987_step (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (H : MarkH c bl q M) (hB : MarkB q g1)
    (hG : StrmG q g1 l i s g) (h1 : q.ps s = 1) (h108 : g 108 = q.sp + BitVec.ofNat 64 (40 * s))
    (hA : AtD k c D c987 (PAft c g0 bl (M l)) g st) :
    Eventually (step1 Host.exe) (AfterId k c D g0 g1 bl q M l i) st := by
  have hP : PAft c g0 bl (M l) g st.data := hA.p
  obtain ⟨k0, k1, k2, k3, k4⟩ := ok_c987F
  obtain ⟨-, -, -, m0, m1⟩ := mark_memF
  obtain ⟨hlst, hid⟩ := scan_conds (k := k) H hB hG.toScanG (A := c987) (d := st.data)
  have hS := H.SLt
  have hs := hG.sLt
  have hi := hG.ilt
  obtain ⟨hel, hew⟩ := H.ent s hs
  obtain ⟨w1, w2⟩ := hew l _ hP.mem
  have b13 : (c987.envAt k g st.data).base 13 = q.sp + BitVec.ofNat 64 (40 * s) :=
    (Env.base_eq (show (c987.envAt k g st.data).regions[13]? = some (g 108, 40) from rfl)).trans h108
  have ld : (Sym.load 13 16 8).eval (c987.envAt k g st.data) = BitVec.ofNat 64 (q.ep s).toNat :=
    loadR b13 (by rw [addr_add]; exact w1)
  have hnull := eqS_eval (b := .lit 0) (y := 0) ld rfl (q.ep s).isLt (by decide)
  have hep : (q.ep s).toNat = 0 ↔ q.ep s = 0 := ⟨fun h ↦ BitVec.eq_of_toNat_eq h, fun h ↦ by rw [h]; rfl⟩
  have hfew : q.ep s ≠ 0 → (leS (.load 13 24 8) (.lit 21)).eval (c987.envAt k g st.data) = decide (q.el s ≤ 21) :=
    fun h ↦ leS_eval (loadR b13 (by rw [addr_add]; exact w2 h)) rfl hel (by decide)
  have missN : (SBool.cmp .eq .W64 (.load 13 16 8) (.lit 0)).eval (c987.envAt k g st.data) = true →
      ¬ LoopS q (q.y (q.fs l + i)) := fun h hs' ↦ by
    have h2 := hs'.2.2.1
    rw [hG.id] at h2
    exact h2 (hep.mp (of_decide_eq_true (hnull.symm.trans h)))
  have full : (SBool.cmp .eq .W64 (.load 13 16 8) (.lit 0)).eval (c987.envAt k g st.data) = false → q.ep s ≠ 0 :=
    fun h h2 ↦ of_decide_eq_false (hnull.symm.trans h) (hep.mpr h2)
  have missF : (SBool.cmp .eq .W64 (.load 13 16 8) (.lit 0)).eval (c987.envAt k g st.data) = false →
      (leS (.load 13 24 8) (.lit 21)).eval (c987.envAt k g st.data) = true → ¬ LoopS q (q.y (q.fs l + i)) :=
    fun h h' hs' ↦ by
      have h2 := hs'.2.2.2
      rw [hG.id] at h2
      exact Nat.not_le_of_lt h2 (of_decide_eq_true ((hfew (full h)).symm.trans h'))
  have hitM : (SBool.cmp .eq .W64 (.load 13 16 8) (.lit 0)).eval (c987.envAt k g st.data) = false →
      (leS (.load 13 24 8) (.lit 21)).eval (c987.envAt k g st.data) = false → MarkIs q l s := fun h h' ↦
    .inl ⟨i, hi, hG.id.symm, ⟨hG.sNe, h1, full h,
      Nat.lt_of_not_le (of_decide_eq_false ((hfew (full h)).symm.trans h'))⟩, hG.no⟩
  have hval : ((Sym.un .trunc .W32 (.var 106)).eval (c987.envAt k g st.data)).toNat = s := by
    show (UnOp.apply .trunc .W32 (g 106)).toNat = s
    rw [hG.g106]
    exact trunc32_toNat (by omega)
  have toLast : ∀ {S : SState} {e : Sym} {v : Nat} {st' : MachineState}, edgeOk2 [] c987 c993 12 S limMk = true →
      (∀ i < 4, findWrite 12 (24 + i) S.mem = some (e, i)) → (e.eval (c987.envAt k g st.data)).toNat = v →
      MarkIs q l v → lastS.eval (c987.envAt k g st.data) = true → Match (c987.envAt k g st.data) S st'.data →
      st'.pc = Host.addrOf (k + c993.i) → AfterId k c D g0 g1 bl q M l i st' := fun hk hw hv hmk hc hm hpc ↦
    have hlast := of_decide_eq_true (hlst.symm.trans hc)
    .inl ⟨hlast, mark_last he H (A := c987) (mA := [(108, 40)]) rfl rfl rfl hk hw hG.toLstG hv hmk hA hP hlast hm hpc⟩
  have toMore : ∀ {S : SState} {e : Sym} {v : Nat} {st' : MachineState}, edgeOk2 σL c987 c954 12 S limMk = true →
      (∀ i < 4, findWrite 12 (24 + i) S.mem = some (e, i)) → (e.eval (c987.envAt k g st.data)).toNat = v →
      MarkIs q l v → lastS.eval (c987.envAt k g st.data) = false → Match (c987.envAt k g st.data) S st'.data →
      st'.pc = Host.addrOf (k + c954.i) → AfterId k c D g0 g1 bl q M l i st' := fun hk hw hv hmk hc hm hpc ↦
    have hlast := of_decide_eq_false (hlst.symm.trans hc)
    .inr (.inl (mark_more he hl H (A := c987) (mA := [(108, 40)]) rfl rfl rfl rfl hk hw hG.toLstG hv hmk hA hP
      (by have := hG.lt; omega) hm hpc))
  have toNext : ∀ {st' : MachineState}, ¬ LoopS q (q.y (q.fs l + i)) → idEndS.eval (c987.envAt k g st.data) = false →
      Match (c987.envAt k g st.data) wk987.S1 st'.data → st'.pc = Host.addrOf (k + c974.i) →
      AfterId k c D g0 g1 bl q M l i st' := fun hno hc hm hpc ↦
    have hend := of_decide_eq_false (hid.symm.trans hc)
    .inr (.inr (scan_next he hl H (A := c987) (mA := [(101, 32), (108, 40)]) rfl rfl rfl rfl k2 hG.toScanG hno hA hP
      (by omega) hm hpc))
  have hend : idEndS.eval (c987.envAt k g st.data) = true → i + 1 = q.ln l := fun h ↦
    of_decide_eq_true (hid.symm.trans h)
  exact At2.walk hp hA wk987 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun _ ⟨hm, hc, hpc⟩ ↦ .done _ (toLast k0 m0 (v := 4294967295) rfl
        (no_mark hG.toScanG (missN hc.2.2.1) (hend hc.2.1))
        hc.1 hm hpc),
      fun _ ⟨hm, hc, hpc⟩ ↦ .done _ (toMore k1 m0 (v := 4294967295) rfl
        (no_mark hG.toScanG (missN hc.2.2.1) (hend hc.2.1)) hc.1 hm hpc),
      fun _ ⟨hm, hc, hpc⟩ ↦ .done _ (toNext (missN hc.2.1) hc.1 hm hpc),
      fun _ ⟨hm, hc, hpc⟩ ↦ .done _ (toLast k0 m0 (v := 4294967295) rfl
        (no_mark hG.toScanG (missF hc.2.2.2.1 hc.2.2.1) (hend hc.2.1)) hc.1 hm hpc),
      fun _ ⟨hm, hc, hpc⟩ ↦ .done _ (toMore k1 m0 (v := 4294967295) rfl
        (no_mark hG.toScanG (missF hc.2.2.2.1 hc.2.2.1) (hend hc.2.1)) hc.1 hm hpc),
      fun _ ⟨hm, hc, hpc⟩ ↦ .done _ (toNext (missF hc.2.2.1 hc.2.1) hc.1 hm hpc),
      fun _ ⟨hm, hc, hpc⟩ ↦ .done _ (toLast k3 m1 hval (hitM hc.2.2.1 hc.2.1) hc.1 hm hpc),
      fun _ ⟨hm, hc, hpc⟩ ↦ .done _ (toMore k4 m1 hval (hitM hc.2.2.1 hc.2.1) hc.1 hm hpc), trivial⟩

/-- **A list's ids**, from id `i` (974), `r` more after it: the list marked. -/
theorem scan_loop (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (H : MarkH c bl q M) (hB : MarkB q g1) :
    ∀ (r : Nat) {i : Nat} {g : Nat → BitVec 64} {st : MachineState}, i + r + 1 = q.ln l → ScanG q g1 l i g →
      g 105 = q.hp + BitVec.ofNat 64 (4 * (q.fs l + i)) → AtD k c D c974 (PAft c g0 bl (M l)) g st →
      Eventually (step1 Host.exe) (fun st' ↦
        (l + 1 = q.L ∧ ∃ g', (∀ j < 101, g' j = g1 j) ∧ AtD k c D c993 (PAft c g0 bl (M q.L)) g' st') ∨
        ∃ g', LstG q g1 (l + 1) g' ∧ AtD k c D c954 (PAft c g0 bl (M (l + 1))) g' st') st := by
  intro r
  induction r with
  | zero =>
    intro i g st hr hG h105 hA
    have fin : ∀ st', AfterId k c D g0 g1 bl q M l i st' → Eventually (step1 Host.exe) (fun st' ↦
        (l + 1 = q.L ∧ ∃ g', (∀ j < 101, g' j = g1 j) ∧ AtD k c D c993 (PAft c g0 bl (M q.L)) g' st') ∨
        ∃ g', LstG q g1 (l + 1) g' ∧ AtD k c D c954 (PAft c g0 bl (M (l + 1))) g' st') st' := fun st' h ↦ by
      rcases h with h | h | ⟨g', h, -⟩
      · exact .done _ (.inl h)
      · exact .done _ (.inr h)
      · have := h.ilt
        omega
    refine (c974_step hp he hl H hB hG h105 hA).bind fun st1 h ↦ h.elim (fin st1) fun ⟨s, g2, h1, h2, h3⟩ ↦ ?_
    refine (c980_step hp he hl H hB h1 h2 h3).bind fun st2 h ↦ h.elim (fin st2) fun ⟨g3, h4, h5, h6, h7⟩ ↦ ?_
    exact (c987_step hp he hl H hB h4 h5 h6 h7).bind fin
  | succ r ih =>
    intro i g st hr hG h105 hA
    have fin : ∀ st', AfterId k c D g0 g1 bl q M l i st' → Eventually (step1 Host.exe) (fun st' ↦
        (l + 1 = q.L ∧ ∃ g', (∀ j < 101, g' j = g1 j) ∧ AtD k c D c993 (PAft c g0 bl (M q.L)) g' st') ∨
        ∃ g', LstG q g1 (l + 1) g' ∧ AtD k c D c954 (PAft c g0 bl (M (l + 1))) g' st') st' := fun st' h ↦ by
      rcases h with h | h | ⟨g', h, h', h''⟩
      · exact .done _ (.inl h)
      · exact .done _ (.inr h)
      · exact ih (by omega) h h' h''
    refine (c974_step hp he hl H hB hG h105 hA).bind fun st1 h ↦ h.elim (fin st1) fun ⟨s, g2, h1, h2, h3⟩ ↦ ?_
    refine (c980_step hp he hl H hB h1 h2 h3).bind fun st2 h ↦ h.elim (fin st2) fun ⟨g3, h4, h5, h6, h7⟩ ↦ ?_
    exact (c987_step hp he hl H hB h4 h5 h6 h7).bind fin

/-- **The lists' loop**, from list `l` (954), `r` more after it: all marked, at 993. -/
theorem marks_loop (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (H : MarkH c bl q M) (hB : MarkB q g1) :
    ∀ (r : Nat) {l : Nat} {g : Nat → BitVec 64} {st : MachineState}, l + r + 1 = q.L → LstG q g1 l g →
      AtD k c D c954 (PAft c g0 bl (M l)) g st → Eventually (step1 Host.exe) (fun st' ↦
        ∃ g', (∀ j < 101, g' j = g1 j) ∧ AtD k c D c993 (PAft c g0 bl (M q.L)) g' st') st := by
  intro r
  induction r with
  | zero =>
    intro l g st hr hG hA
    refine (c954_step hp he hl H hB hG hA).bind fun st1 h ↦ ?_
    rcases h with ⟨-, h⟩ | ⟨g', h, -⟩ | ⟨g', h1, h2, h3⟩
    · exact .done _ h
    · have := h.lt
      omega
    · refine (scan_loop hp he hl H hB (q.ln l - 1) (by have := h1.ilt; omega) h1 h2 h3).bind fun st2 h ↦ ?_
      rcases h with ⟨-, h⟩ | ⟨g', h, -⟩
      · exact .done _ h
      · have := h.lt
        omega
  | succ r ih =>
    intro l g st hr hG hA
    refine (c954_step hp he hl H hB hG hA).bind fun st1 h ↦ ?_
    rcases h with ⟨-, h⟩ | ⟨g', h, h'⟩ | ⟨g', h1, h2, h3⟩
    · exact .done _ h
    · exact ih (by omega) h h'
    · refine (scan_loop hp he hl H hB (q.ln l - 1) (by have := h1.ilt; omega) h1 h2 h3).bind fun st2 h ↦ ?_
      rcases h with ⟨-, h⟩ | ⟨g', h, h'⟩
      · exact .done _ h
      · exact ih (by omega) h h'

/-- **The marks**, from 931 to 993: every list marked. -/
theorem marks_all (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (H : MarkH c bl q M) (hB : MarkB q g)
    (hA : AtD k c D c931 (PAft c g0 bl (M 0)) g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', (∀ j < 101, g' j = g j) ∧ AtD k c D c993 (PAft c g0 bl (M q.L)) g' st') st := by
  have hP : PAft c g0 bl (M 0) g st.data := hA.p
  obtain ⟨k0, k1⟩ := ok_c931F
  have h1 := H.lLe
  have h2 := H.lLt
  have hz : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 45) (.var 45)) (.lit 0)).eval (c931.envAt k g st.data) =
      decide (q.L = 0) := by
    refine eqS_eval (x := q.L) (y := 0) ?_ rfl (by omega) (by decide)
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
    exact hB.g45
  refine At2.walk hp hA wk931 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have h0 := of_decide_eq_true (hz.symm.trans hc.1)
    have hD := edge_D he (A := c931) (B := c993) (mA := []) (mB := []) rfl rfl rfl rfl rfl rfl (σ := []) (by decide) k0
      hA
      hP (H.held 0) hm hpc (fun _ _ ↦ fresh2_none (by decide)) (fun x hx ↦ by cases hx)
    rw [h0]
    exact .done _ ⟨_, fun _ _ ↦ rfl, hD⟩
  · have h0 := of_decide_eq_false (hz.symm.trans hc.1)
    have hoff : ∀ j < 101, gOf [(101, .var 34)] (c931.envAt k g st.data) j = g j := fun j hj ↦
      gOf_below (n := 101) (by decide) hj
    have h101 : gOf [(101, .var 34)] (c931.envAt k g st.data) 101 = q.lp + BitVec.ofNat 64 (32 * 0) :=
      ((gOf_at (E := c931.envAt k g st.data) (x := .var 34) rfl).trans hB.g34).trans (BitVec.add_zero _).symm
    have hD := edge_D he (A := c931) (B := c954) (mA := []) (mB := [(101, 32)]) rfl rfl rfl rfl rfl rfl
      (σ := [(101, .var 34)]) (by decide) k1 hA hP (H.held 0) hm hpc
      (fun hL _ ↦ by
        obtain ⟨σ1, hrt⟩ := hL.rt
        obtain ⟨w1, w2, w3, -⟩ := slot_heap hrt (H.lpB (Nat.pos_of_ne_zero fun e ↦ h0 e)) (o := 32 * 0) (n := 32)
          (show 32 * 0 + 32 ≤ 32 * q.lcap by omega) (by decide)
        exact fresh_blk he hl (A := c931) (B := c954) (more := []) rfl rfl hA (w := 101) (n := 32) rfl rfl
          (rs2_gOf (by decide)) (by decide) (by rw [h101]; exact w1) (by rw [h101]; exact w2) (by rw [h101]; exact w3))
      (al_win (E := c954.envAt k (gOf [(101, .var 34)] (c931.envAt k g st.data)) st'.data) (w := 101) (n := 32) rfl)
    exact marks_loop hp he hl H hB (q.L - 1) (by omega)
      { keep := hoff, g101 := h101, lt := Nat.pos_of_ne_zero h0 } hD

#guard_axioms marks_all

end

end ProverX64V3Clmul.Execute.ExecOnce
