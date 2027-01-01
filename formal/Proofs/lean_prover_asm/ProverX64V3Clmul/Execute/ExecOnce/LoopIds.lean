module

public import ProverX64V3Clmul.Execute.ExecOnce.LoopNext
public import ProverX64V3Clmul.Execute.ExecOnce.Steps4
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): a part's ids into `hint_streams` (800 to 835)

Each of the part's `m` ids is `u32::MAX` (no stream) or the number of one of the part's `n` names; `hint_streams` gets
`u32::MAX` or that name's global id. Id `j` is read at 823, a global id at 831, `hint_streams`' slot `l0 + j` written at
817. The panic of `gids[id]` (3371) is dead: an id is below `n`.

- `IdsH`: what the loop asks of the function's blocks and of a family `M j` of memory facts, `j` ids done: they give
  the ids `x` and the values `v`, and a write of `v j` to the slot takes `M j` to `M (j + 1)` (`push`);
- `c823_step`, `c831_step`, `c817_step`; `ids_loop`: from 823 at any id to 835 with all of them done;
- `c800_step`, `ids_all`: from 800, no `reserve`: the buffer was allocated for all the hints, one id each (`room`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.Execute.SegRun (Fr)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)

@[expose] public section

/-- **The loop's blocks and memory**: the `m` ids at `ip`, the `n` global ids at `gp`, `hint_streams`' buffer at `hp`,
of capacity `cap`, `l0` ids in it before the part. -/
structure IdsH (c : Call) (bl : List Region) (ip gp hp : BitVec 64) (m n l0 icap cap : Nat) (x v : Nat → Nat)
    (M : Nat → DataMem → Prop) : Prop where
  ipB : (ip, 4 * icap) ∈ bl
  mLe : m ≤ icap
  gpB : n ≠ 0 → (gp, 4 * n) ∈ bl
  hpB : (hp, 4 * cap) ∈ bl
  room : l0 + m ≤ cap
  mLt : 4 * m < 2 ^ 64
  nLt : n < 2 ^ 32
  held : ∀ j, HeldM c bl (M j)
  read : ∀ j < m, ∀ d, M j d → WordAt d (ip + BitVec.ofNat 64 (4 * j)) 4 (x j) ∧
    (x j = 4294967295 ∧ v j = 4294967295 ∨ x j < n ∧ WordAt d (gp + BitVec.ofNat 64 (4 * x j)) 4 (v j))
  vLt : ∀ j < m, v j < 2 ^ 32
  push : ∀ j < m, ∀ d d', M j d → (∀ a, Held c bl a → ¬ InRange (hp + BitVec.ofNat 64 (4 * (l0 + j))) 4 a →
    d'.get? a = d.get? a) → WordAt d' (hp + BitVec.ofNat 64 (4 * (l0 + j))) 4 (v j) → M (j + 1) d'

/-- **The loop's ghosts** with `j` ids done, `g1` those before the loop. -/
structure IdsG (g1 : Nat → BitVec 64) (ip gp hp : BitVec 64) (m n l0 j : Nat) (g : Nat → BitVec 64) : Prop where
  keep : ∀ i < 110, g i = g1 i
  g70 : g 70 = hp
  g72 : g 72 = gp
  g74 : g 74 = BitVec.ofNat 64 n
  g88 : g 88 = ip
  g110 : g 110 = BitVec.ofNat 64 (4 * j)
  g111 : g 111 = BitVec.ofNat 64 (4 * m)
  g112 : g 112 = BitVec.ofNat 64 (l0 + j)

/-- **At 823**: id `j`'s slot at ghost 113. -/
structure PId [Kraken.Labels] (c : Call) (g0 g1 : Nat → BitVec 64) (bl : List Region) (ip gp hp : BitVec 64)
    (m n l0 j : Nat) (M : DataMem → Prop) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends PAft c g0 bl M g d where
  gh : IdsG g1 ip gp hp m n l0 j g
  lt : j < m
  slot : g 113 = ip + BitVec.ofNat 64 (4 * j)

/-- **At 831**: id `j` is `x` (ghost 114), below `n`; its global id's slot at ghost 118. -/
structure PGid [Kraken.Labels] (c : Call) (g0 g1 : Nat → BitVec 64) (bl : List Region) (ip gp hp : BitVec 64)
    (m n l0 j x : Nat) (M : DataMem → Prop) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends PAft c g0 bl M g d where
  gh : IdsG g1 ip gp hp m n l0 j g
  lt : j < m
  xLt : x < n
  g114 : g 114 = BitVec.ofNat 64 x
  slot : g 118 = gp + BitVec.ofNat 64 (4 * x)

/-- **At 817**: the value `v` to write (ghost 115); `hint_streams`' slot at ghost 119. -/
structure PPush [Kraken.Labels] (c : Call) (g0 g1 : Nat → BitVec 64) (bl : List Region) (ip gp hp : BitVec 64)
    (m n l0 j v : Nat) (M : DataMem → Prop) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends PAft c g0 bl M g d where
  gh : IdsG g1 ip gp hp m n l0 j g
  lt : j < m
  g115 : g 115 = BitVec.ofNat 64 v
  slot : g 119 = hp + BitVec.ofNat 64 (4 * (l0 + j))

/-- **At 835**: all the part's ids pushed, `hint_streams`' length at ghost 112. -/
structure PIdsE [Kraken.Labels] (c : Call) (g0 g1 : Nat → BitVec 64) (bl : List Region) (n1 : Nat)
    (M : DataMem → Prop) (g : Nat → BitVec 64) (d : MachineData) : Prop extends PAft c g0 bl M g d where
  keep : ∀ i < 110, g i = g1 i
  len : g 112 = BitVec.ofNat 64 n1

/-! ## The edges' ghosts -/

def σMax : List (Nat × Sym) :=
  [(115, .lit 4294967295), (119, .bin .add .W64 (.var 70) (.bin .mul .W64 (.var 112) (.lit 4)))]

def σGid : List (Nat × Sym) :=
  [(114, .load 12 0 4), (118, .bin .add .W64 (.var 72) (.bin .mul .W64 (.load 12 0 4) (.lit 4)))]

def σVal : List (Nat × Sym) :=
  [(115, .load 12 0 4), (119, .bin .add .W64 (.var 70) (.bin .mul .W64 (.var 112) (.lit 4)))]

def σLast : List (Nat × Sym) := [(112, .bin .add .W64 (.var 112) (.lit 1))]

/-- Into the loop, at the first id. -/
def σ823 : List (Nat × Sym) :=
  [(110, .lit 0), (111, .bin .shl .W64 (.var 89) (.lit 2)), (112, .var 66), (113, .bin .add .W64 (.var 88) (.lit 0))]

def σId : List (Nat × Sym) :=
  [(110, .bin .add .W64 (.lit 4) (.var 110)), (112, .bin .add .W64 (.var 112) (.lit 1)),
    (113, .bin .add .W64 (.var 88) (.bin .add .W64 (.lit 4) (.var 110)))]

end

public section

/-- The loop's edges, its reads writing the frame only and its push four bytes of region 12. -/
theorem ok_ids : edgeOk2 σMax c823 c817 12 wk823.S0 lim0 = true ∧ edgeOk2 σGid c823 c831 12 wk823.S1 lim0 = true ∧
    edgeOk2 σVal c831 c817 12 wk831.S0 lim0 = true ∧ edgeOk2 σLast c817 c835 12 wk817.S0 (limW 12 4) = true ∧
    edgeOk2 σId c817 c823 12 wk817.S0 (limW 12 4) = true :=
  ok_idsF

/-- What 817 writes. -/
theorem push_mem : ∀ i < 4, findWrite 12 (0 + i) wk817.S0.mem = some (.un .trunc .W32 (.var 115), i) :=
  push_memF

theorem mul4 (a : Nat) : BitVec.ofNat 64 a * BitVec.ofNat 64 4 = BitVec.ofNat 64 (4 * a) := by
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

theorem add4 (j : Nat) : BitVec.ofNat 64 4 + BitVec.ofNat 64 (4 * j) = BitVec.ofNat 64 (4 * (j + 1)) := by
  rw [← BitVec.ofNat_add]
  congr 1
  omega

theorem IdsG.of_keep {g1 g g' : Nat → BitVec 64} {ip gp hp : BitVec 64} {m n l0 j : Nat}
    (h : IdsG g1 ip gp hp m n l0 j g) (hg : ∀ i < 113, g' i = g i) : IdsG g1 ip gp hp m n l0 j g' where
  keep := fun i hi ↦ (hg i (by omega)).trans (h.keep i hi)
  g70 := (hg 70 (by decide)).trans h.g70
  g72 := (hg 72 (by decide)).trans h.g72
  g74 := (hg 74 (by decide)).trans h.g74
  g88 := (hg 88 (by decide)).trans h.g88
  g110 := (hg 110 (by decide)).trans h.g110
  g111 := (hg 111 (by decide)).trans h.g111
  g112 := (hg 112 (by decide)).trans h.g112

/-- Both orders of a base and an index reach region `r`'s base. -/
theorem both_ok [Kraken.Labels] {E : Env} {a b : Sym} {r : Nat} (h : a.eval E + b.eval E = E.base r) :
    ∀ q ∈ both a b r, q.1.eval E = E.base q.2.1 + BitVec.ofInt 64 q.2.2 := fun q hq ↦ by
  have hz : ∀ y : BitVec 64, y = y + BitVec.ofInt 64 0 := fun y ↦ (BitVec.add_zero y).symm
  simp only [both, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [h]
    exact hz _
  · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [BitVec.add_comm, h]
    exact hz _

section
variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop} {bl : List Region}
  {g : Nat → BitVec 64} {st : MachineState} {P : (Nat → BitVec 64) → MachineData → Prop}

/-- A held byte is not in the frame. -/
theorem held_off (he : Entry c) {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    (hA : AtD k c D B P g st) {σ' : RtState} (hrt : c.fr.RtNow σ' bl st.data) {a : BitVec 64} (ha : Held c bl a) :
    ¬ InLim (B.envAt k g st.data) lim0 a := by
  rcases ha with ⟨X, hX, hin⟩ | ⟨b, n, hb, hin⟩
  · obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr hin
    rintro ⟨q, hq, b, sz, hbr, h1, h2⟩
    rw [lim0, List.mem_singleton] at hq
    subst hq
    rw [env_region0 hrs, Option.some.injEq, Prod.mk.injEq,
      show g 17 = c.fr.base from hA.fixed.base_eq] at hbr
    obtain ⟨rfl, rfl⟩ := hbr
    dsimp only at h1 h2
    obtain ⟨j, hj, he'⟩ := addr_of_range (b := c.fr.base) (a := X.1 + BitVec.ofNat 64 i)
      (n := frameSize + 8) (by omega) (by omega)
    exact Fr.heapish_not_clean (hrt.heapish hX i hi) he.ok.frame_clean hj he'
  · obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr hin
    exact not_frame he hrs (hA.fixed.base_eq.trans rfl) hb hi

/-- **A leaf that writes the frame and `n` bytes of the window** keeps the other held bytes. -/
theorem held_win (he : Entry c) {B : Cut2} {w n : Nat} (hrs : B.rs = rs2 ++ [(w, n)]) (hA : AtD k c D B P g st)
    {S : SState} {d1 : MachineData} (hm : Match (B.envAt k g st.data) S d1) (hW : writesWithin S (limW 12 n) = true)
    {σ' : RtState} (hrt : c.fr.RtNow σ' bl st.data) {a : BitVec 64} (ha : Held c bl a)
    (hout : ¬ InRange (g w) n a) : d1.dmem.get? a = st.data.dmem.get? a := by
  refine hm.sameOutside_within hA.wf hW a fun h ↦ ?_
  rcases inLim_append.mp (show InLim (B.envAt k g st.data) (lim0 ++ [(12, 0, n)]) a from h) with h | h
  · exact held_off he (more := [(52, 32), (156, 16), (w, n)]) hrs hA hrt ha h
  · obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
    obtain rfl := List.mem_singleton.mp hq
    have hb' : (B.regions g)[12]? = some (b, sz) := hb
    rw [Cut.regions_get, hrs] at hb'
    have hb2 : some (g w, n) = some (b, sz) := hb'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2)
    dsimp only at h1 h2
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := g w) (a := a) (n := n) (by omega) (by omega)
    exact hout (ProverX64V3Clmul.Hints.inRange_off0 hi)

end

variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop} {bl : List Region} {g0 g g1 : Nat → BitVec 64}
  {st : MachineState} {ip gp hp : BitVec 64} {m n l0 icap cap j : Nat} {x v : Nat → Nat} {M : Nat → DataMem → Prop}

/-- **823's step**: no stream, to the push of `u32::MAX` (817); else to the global id (831). -/
theorem c823_step (hpl : Placed code k) (he : Entry c) (hl : EoLabs c) (H : IdsH c bl ip gp hp m n l0 icap cap x v M)
    (hA : AtD k c D c823 (PId c g0 g1 bl ip gp hp m n l0 j (M j)) g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', AtD k c D c817 (PPush c g0 g1 bl ip gp hp m n l0 j (v j) (M j)) g' st') ∨
      ∃ g', AtD k c D c831 (PGid c g0 g1 bl ip gp hp m n l0 j (x j) (M j)) g' st') st := by
  have hP : PId c g0 g1 bl ip gp hp m n l0 j (M j) g st.data := hA.p
  have hrs : c823.rs = baseRs ++ [(52, 32), (156, 16), (113, 4)] := rfl
  obtain ⟨hk0, hk1, -⟩ := ok_ids
  obtain ⟨hw, hx⟩ := H.read j hP.lt _ hP.mem
  have hnl := H.nLt
  have hroom := H.room
  have hjm := hP.lt
  have hxl : x j < 2 ^ 64 := by
    rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have hb12 : (c823.envAt k g st.data).base 12 = ip + BitVec.ofNat 64 (4 * j) :=
    (Env.base_eq (show (c823.envAt k g st.data).regions[12]? = some (g 113, 4) from rfl)).trans hP.slot
  have hld : (c823.envAt k g st.data).load 12 0 4 = BitVec.ofNat 64 (x j) :=
    load12 hb12 rfl (by rw [BitVec.add_zero]; exact hw)
  have hmax : (SBool.cmp .eq .W64 (.load 12 0 4) (.lit 4294967295)).eval (c823.envAt k g st.data) =
      decide (x j = 4294967295) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64]
    rw [hld, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    exact ⟨ofNat_eq hxl (by decide), fun h ↦ by rw [h]⟩
  obtain ⟨σ', hrt0⟩ := hP.rt
  refine At2.walk hpl hA wk823 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨_, hc, _⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `u32::MAX`
    have h0 : x j = 4294967295 := of_decide_eq_true (hmax.symm.trans hc.1)
    have hv : v j = 4294967295 := by
      rcases hx with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · omega
    have hpc' : st'.pc = Host.addrOf (k + c817.i) := hpc
    have hlow : ∀ i < 113, gOf σMax (c823.envAt k g st.data) i = g i := fun i hi ↦
      gOf_below (n := 113) (by decide) hi
    have hL : PAft c g0 bl (M j) (gOf σMax (c823.envAt k g st.data)) st'.data :=
      hP.toPAft.leaf he hrs hA (H.held j) hm (edgeOk2_within hk0) fun i hi ↦ hlow i (by omega)
    obtain ⟨σ1, hrt⟩ := hL.rt
    have hs : gOf σMax (c823.envAt k g st.data) 119 = hp + BitVec.ofNat 64 (4 * (l0 + j)) := by
      show Sym.eval (c823.envAt k g st.data) (.bin .add .W64 (.var 70) (.bin .mul .W64 (.var 112) (.lit 4))) = _
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [show (c823.envAt k g st.data).vars 70 = hp from hP.gh.g70,
        show (c823.envAt k g st.data).vars 112 = _ from hP.gh.g112, mul4]
    obtain ⟨w1, w2, w3, -⟩ := slot_heap hrt H.hpB (o := 4 * (l0 + j)) (n := 4)
      (show 4 * (l0 + j) + 4 ≤ 4 * cap by omega) (by decide)
    have w1' : NoWrap (gOf σMax (c823.envAt k g st.data) 119) 4 := by rw [hs]; exact w1
    have w2' : Mapped st'.data.dmem (gOf σMax (c823.envAt k g st.data) 119) 4 := by rw [hs]; exact w2
    have w3' : ∀ i < 4, c.fr.Heapish (gOf σMax (c823.envAt k g st.data) 119 + BitVec.ofNat 64 i) := by
      rw [hs]; exact w3
    have hba : (c817.envAt k (gOf σMax (c823.envAt k g st.data)) st'.data).base 12 =
        gOf σMax (c823.envAt k g st.data) 119 := Env.base_eq rfl
    exact .done _ (.inl ⟨_, At2.next hA hm hpc' hk0
      (fresh_blk he hl (A := c823) (B := c817) (more := [(113, 4)]) rfl rfl hA (w := 119) (n := 4) rfl rfl
        (rs2_gOf (by decide)) (by decide) w1' w2' w3')
      (both_ok (by
        rw [hba, hs]
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        rw [show (c817.envAt k (gOf σMax (c823.envAt k g st.data)) st'.data).vars 70 = hp from
            (hlow 70 (by decide)).trans hP.gh.g70,
          show (c817.envAt k (gOf σMax (c823.envAt k g st.data)) st'.data).vars 112 = _ from
            (hlow 112 (by decide)).trans hP.gh.g112, mul4]))
      (frameAl_carry (A := c823) (B := c817) (g := g) (d := st.data)
        (mA := [(113, 4)]) (mB := [(119, 4)]) rfl rfl (by rfl) (by rfl)
        fun q hq ↦ hA.m.bounds q.1 q.2 hq)
      (frame_covD (A := c823) (B := c817) (mA := [(52, 32), (156, 16), (113, 4)])
        (mB := [(52, 32), (156, 16), (119, 4)]) rfl rfl rfl rfl (by rfl))
      { toPAft := hL
        gh := hP.gh.of_keep hlow
        lt := hP.lt
        g115 := by
          rw [hv]
          rfl
        slot := hs }⟩)
  · -- `gids[id]`'s panic: dead
    exfalso
    have h0 : x j ≠ 4294967295 := of_decide_eq_false (hmax.symm.trans hc.2.1)
    have hxn : x j < n := by
      rcases hx with ⟨h, -⟩ | ⟨h, -⟩
      · exact absurd h h0
      · exact h
    have hnl64 : n < 2 ^ 64 := Nat.lt_trans hnl (by decide)
    have a1 : (BitVec.ofNat 64 n).ult (BitVec.ofNat 64 (x j)) = false := by
      unfold BitVec.ult
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnl64, Nat.mod_eq_of_lt hxl]
      exact decide_eq_false (Nat.not_lt.mpr (Nat.le_of_lt hxn))
    have a2 : (BitVec.ofNat 64 n == BitVec.ofNat 64 (x j)) = false :=
      beq_eq_false_iff_ne.mpr fun h ↦ Nat.ne_of_gt hxn (ofNat_eq hnl64 hxl h)
    have h1 : (SBool.or (.cmp .ult .W64 (.var 74) (.load 12 0 4)) (.cmp .eq .W64 (.var 74) (.load 12 0 4))).eval
        (c823.envAt k g st.data) = false := by
      simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64]
      rw [hld, show (c823.envAt k g st.data).vars 74 = BitVec.ofNat 64 n from hP.gh.g74, a1, a2]
      rfl
    exact absurd (h1.symm.trans hc.1) (by decide)
  · -- a name's number
    have h0 : x j ≠ 4294967295 := of_decide_eq_false (hmax.symm.trans hc.2.1)
    have hxn : x j < n := by
      rcases hx with ⟨h, -⟩ | ⟨h, -⟩
      · exact absurd h h0
      · exact h
    have hpc' : st'.pc = Host.addrOf (k + c831.i) := hpc
    have hlow : ∀ i < 113, gOf σGid (c823.envAt k g st.data) i = g i := fun i hi ↦
      gOf_below (n := 113) (by decide) hi
    have hL : PAft c g0 bl (M j) (gOf σGid (c823.envAt k g st.data)) st'.data :=
      hP.toPAft.leaf he hrs hA (H.held j) hm (edgeOk2_within hk1) fun i hi ↦ hlow i (by omega)
    obtain ⟨σ1, hrt⟩ := hL.rt
    have h114 : gOf σGid (c823.envAt k g st.data) 114 = BitVec.ofNat 64 (x j) := hld
    have hs : gOf σGid (c823.envAt k g st.data) 118 = gp + BitVec.ofNat 64 (4 * x j) := by
      show Sym.eval (c823.envAt k g st.data) (.bin .add .W64 (.var 72) (.bin .mul .W64 (.load 12 0 4) (.lit 4))) = _
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [show (c823.envAt k g st.data).vars 72 = gp from hP.gh.g72, hld, mul4]
    obtain ⟨w1, w2, w3, -⟩ := slot_heap hrt (H.gpB (by omega)) (o := 4 * x j) (n := 4)
      (show 4 * x j + 4 ≤ 4 * n by omega) (by decide)
    have w1' : NoWrap (gOf σGid (c823.envAt k g st.data) 118) 4 := by rw [hs]; exact w1
    have w2' : Mapped st'.data.dmem (gOf σGid (c823.envAt k g st.data) 118) 4 := by rw [hs]; exact w2
    have w3' : ∀ i < 4, c.fr.Heapish (gOf σGid (c823.envAt k g st.data) 118 + BitVec.ofNat 64 i) := by
      rw [hs]; exact w3
    have hba : (c831.envAt k (gOf σGid (c823.envAt k g st.data)) st'.data).base 12 =
        gOf σGid (c823.envAt k g st.data) 118 := Env.base_eq rfl
    exact .done _ (.inr ⟨_, At2.next hA hm hpc' hk1
      (fresh_blk he hl (A := c823) (B := c831) (more := [(113, 4)]) rfl rfl hA (w := 118) (n := 4) rfl rfl
        (rs2_gOf (by decide)) (by decide) w1' w2' w3')
      (both_ok (by
        rw [hba, hs]
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        rw [show (c831.envAt k (gOf σGid (c823.envAt k g st.data)) st'.data).vars 72 = gp from
            (hlow 72 (by decide)).trans hP.gh.g72,
          show (c831.envAt k (gOf σGid (c823.envAt k g st.data)) st'.data).vars 114 = _ from h114, mul4]))
      (frameAl_carry (A := c823) (B := c831) (g := g) (d := st.data)
        (mA := [(113, 4)]) (mB := [(118, 4)]) rfl rfl (by rfl) (by rfl)
        fun q hq ↦ hA.m.bounds q.1 q.2 hq)
      (frame_covD (A := c823) (B := c831) (mA := [(52, 32), (156, 16), (113, 4)])
        (mB := [(52, 32), (156, 16), (118, 4)]) rfl rfl rfl rfl (by rfl))
      { toPAft := hL
        gh := hP.gh.of_keep hlow
        lt := hP.lt
        xLt := hxn
        g114 := h114
        slot := hs }⟩)

/-- **831's step**: the global id loaded, to the push (817). -/
theorem c831_step (hpl : Placed code k) (he : Entry c) (hl : EoLabs c) (H : IdsH c bl ip gp hp m n l0 icap cap x v M)
    (hA : AtD k c D c831 (PGid c g0 g1 bl ip gp hp m n l0 j (x j) (M j)) g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', AtD k c D c817 (PPush c g0 g1 bl ip gp hp m n l0 j (v j) (M j)) g' st') st := by
  have hP : PGid c g0 g1 bl ip gp hp m n l0 j (x j) (M j) g st.data := hA.p
  have hrs : c831.rs = baseRs ++ [(52, 32), (156, 16), (118, 4)] := rfl
  obtain ⟨-, -, hk, -⟩ := ok_ids
  have hnl := H.nLt
  have hroom := H.room
  have hjm := hP.lt
  have hxn := hP.xLt
  have hw : WordAt st.data.dmem (gp + BitVec.ofNat 64 (4 * x j)) 4 (v j) := by
    rcases (H.read j hP.lt _ hP.mem).2 with ⟨h, -⟩ | ⟨-, h⟩
    · omega
    · exact h
  have hb12 : (c831.envAt k g st.data).base 12 = gp + BitVec.ofNat 64 (4 * x j) :=
    (Env.base_eq (show (c831.envAt k g st.data).regions[12]? = some (g 118, 4) from rfl)).trans hP.slot
  have hld : (c831.envAt k g st.data).load 12 0 4 = BitVec.ofNat 64 (v j) :=
    load12 hb12 rfl (by rw [BitVec.add_zero]; exact hw)
  refine At2.walk hpl hA wk831 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hpc' : st'.pc = Host.addrOf (k + c817.i) := hpc
  have hlow : ∀ i < 113, gOf σVal (c831.envAt k g st.data) i = g i := fun i hi ↦
    gOf_below (n := 113) (by decide) hi
  have hL : PAft c g0 bl (M j) (gOf σVal (c831.envAt k g st.data)) st'.data :=
    hP.toPAft.leaf he hrs hA (H.held j) hm (edgeOk2_within hk) fun i hi ↦ hlow i (by omega)
  obtain ⟨σ1, hrt⟩ := hL.rt
  have hs : gOf σVal (c831.envAt k g st.data) 119 = hp + BitVec.ofNat 64 (4 * (l0 + j)) := by
    show Sym.eval (c831.envAt k g st.data) (.bin .add .W64 (.var 70) (.bin .mul .W64 (.var 112) (.lit 4))) = _
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show (c831.envAt k g st.data).vars 70 = hp from hP.gh.g70,
      show (c831.envAt k g st.data).vars 112 = _ from hP.gh.g112, mul4]
  obtain ⟨w1, w2, w3, -⟩ := slot_heap hrt H.hpB (o := 4 * (l0 + j)) (n := 4)
    (show 4 * (l0 + j) + 4 ≤ 4 * cap by omega) (by decide)
  have w1' : NoWrap (gOf σVal (c831.envAt k g st.data) 119) 4 := by rw [hs]; exact w1
  have w2' : Mapped st'.data.dmem (gOf σVal (c831.envAt k g st.data) 119) 4 := by rw [hs]; exact w2
  have w3' : ∀ i < 4, c.fr.Heapish (gOf σVal (c831.envAt k g st.data) 119 + BitVec.ofNat 64 i) := by
    rw [hs]; exact w3
  have hba : (c817.envAt k (gOf σVal (c831.envAt k g st.data)) st'.data).base 12 =
      gOf σVal (c831.envAt k g st.data) 119 := Env.base_eq rfl
  exact .done _ ⟨_, At2.next hA hm hpc' hk
    (fresh_blk he hl (A := c831) (B := c817) (more := [(118, 4)]) rfl rfl hA (w := 119) (n := 4) rfl rfl
      (rs2_gOf (by decide)) (by decide) w1' w2' w3')
    (both_ok (by
      rw [hba, hs]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [show (c817.envAt k (gOf σVal (c831.envAt k g st.data)) st'.data).vars 70 = hp from
          (hlow 70 (by decide)).trans hP.gh.g70,
        show (c817.envAt k (gOf σVal (c831.envAt k g st.data)) st'.data).vars 112 = _ from
          (hlow 112 (by decide)).trans hP.gh.g112, mul4]))
    (frameAl_carry (A := c831) (B := c817) (g := g) (d := st.data)
      (mA := [(118, 4)]) (mB := [(119, 4)]) rfl rfl (by rfl) (by rfl)
      fun q hq ↦ hA.m.bounds q.1 q.2 hq)
    (frame_covD (A := c831) (B := c817) (mA := [(52, 32), (156, 16), (118, 4)])
      (mB := [(52, 32), (156, 16), (119, 4)]) rfl rfl rfl rfl (by rfl))
    { toPAft := hL
      gh := hP.gh.of_keep hlow
      lt := hP.lt
      g115 := hld
      slot := hs }⟩

/-- **817's step**: the value pushed; the last id, to 835; else to the next (823). -/
theorem c817_step (hpl : Placed code k) (he : Entry c) (hl : EoLabs c) (H : IdsH c bl ip gp hp m n l0 icap cap x v M)
    (hA : AtD k c D c817 (PPush c g0 g1 bl ip gp hp m n l0 j (v j) (M j)) g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (j + 1 = m ∧ ∃ g', AtD k c D c835 (PIdsE c g0 g1 bl (l0 + m) (M m)) g' st') ∨
      (j + 1 < m ∧ ∃ g', AtD k c D c823 (PId c g0 g1 bl ip gp hp m n l0 (j + 1) (M (j + 1))) g' st')) st := by
  have hP : PPush c g0 g1 bl ip gp hp m n l0 j (v j) (M j) g st.data := hA.p
  have hrs : c817.rs = baseRs ++ [(52, 32), (156, 16), (119, 4)] := rfl
  obtain ⟨-, -, -, hk0, hk1⟩ := ok_ids
  have hroom := H.room
  have hjm := hP.lt
  have hmLe := H.mLe
  have hoc : 4 * (l0 + j) + 4 ≤ 4 * cap := by omega
  have hreg : (c817.envAt k g st.data).regions[12]? = some (g 119, 4) := rfl
  obtain ⟨σ', hrt⟩ := hP.rt
  -- what the leaf leaves
  have hfin : ∀ st' : MachineState, Match (c817.envAt k g st.data) wk817.S0 st'.data →
      st'.data.df = false ∧ (∃ σ1, c.fr.RtNow σ1 bl st'.data) ∧ M (j + 1) st'.data.dmem := fun st' hm ↦ by
    refine ⟨hm.df.trans hP.df, ⟨σ', rtNow_leaf hA hrt hm (edgeOk2_within hk0) fun q hq b sz hb ↦ ?_⟩,
      H.push j hP.lt _ _ hP.mem (fun a ha hout ↦ ?_) ?_⟩
    · rcases limW_cases hq with rfl | rfl
      · exact frame_writes he hrs hA hrt _ (List.mem_singleton_self _) b sz hb
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hreg.symm.trans hb))
        refine ⟨Nat.le_refl _, fun i hi ↦ ?_⟩
        rw [hP.slot, addr_add]
        exact hrt.safe H.hpB (show 4 * (l0 + j) + i < 4 * cap by omega)
    · exact held_win he (w := 119) (n := 4) rfl hA hm (edgeOk2_within hk0) hrt ha (by rw [hP.slot]; exact hout)
    · have h115 : (UnOp.apply .trunc .W32 (g 115)).toNat = v j := by
        rw [hP.g115]
        exact trunc32_toNat (H.vLt j hP.lt)
      have hw := wordAt_bytes (d := st'.data.dmem) (a := hp + BitVec.ofNat 64 (4 * (l0 + j)))
        (x := UnOp.apply .trunc .W32 (g 115)) (n := 4) (by rw [h115]; exact H.vLt j hP.lt) fun i hi ↦ by
          have h := write_var_byte hm hreg (o := 0) (n := 4) (by decide) push_mem hi
          rw [hP.slot, Nat.zero_add] at h
          rw [h]
          rfl
      rwa [h115] at hw
  have hcov : ∀ a, InLim (c817.envAt k g st.data) (c817.dirty ++ limW 12 4) a ∨ heap c g a ∨ D a →
      ∀ {B : Cut2} {mB : List (Nat × Nat)} {g' : Nat → BitVec 64} {d' : MachineData}, B.rs = baseRs ++ mB →
        B.dirty = lim0 → g' 17 = g 17 → InLim (B.envAt k g' d') B.dirty a ∨ heap c g' a ∨ D a := by
    intro a ha B mB g' d' hB hdB h17
    have hcv := cov_heap (k := k) (c := c) (A := c817) (B := B) (mA := [(52, 32), (156, 16), (119, 4)]) (mB := mB)
      (d := st.data) (d' := d') rfl hB rfl hdB h17 (r := 12) (n := 4) (fun b sz hb a h1 h2 ↦ by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hreg.symm.trans hb))
        obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
        rw [hP.slot, addr_add]
        exact hrt.heapish H.hpB _ (show 4 * (l0 + j) + i < 4 * cap by omega)) a
    rcases ha with h | h | h
    · exact (hcv (.inl h)).imp_right .inl
    · exact (hcv (.inr h)).imp_right .inl
    · exact .inr (.inr h)
  have h112 : ∀ e : Sym, e = .bin .add .W64 (.var 112) (.lit 1) →
      e.eval (c817.envAt k g st.data) = BitVec.ofNat 64 (l0 + (j + 1)) := by
    rintro e rfl
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show (c817.envAt k g st.data).vars 112 = _ from hP.gh.g112, ← BitVec.ofNat_add, Nat.add_assoc]
  have h110 : (Sym.bin .add .W64 (.lit 4) (.var 110)).eval (c817.envAt k g st.data) =
      BitVec.ofNat 64 (4 * (j + 1)) := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show (c817.envAt k g st.data).vars 110 = _ from hP.gh.g110, add4]
  have hcnd : (SBool.cmp .eq .W64 (.var 111) (.bin .add .W64 (.lit 4) (.var 110))).eval (c817.envAt k g st.data) =
      decide (j + 1 = m) := by
    have h1 : (SBool.cmp .eq .W64 (.var 111) (.bin .add .W64 (.lit 4) (.var 110))).eval (c817.envAt k g st.data) =
        (low .W64 (g 111) == low .W64
          ((Sym.bin .add .W64 (.lit 4) (.var 110)).eval (c817.envAt k g st.data))) := rfl
    have hj4 : 4 * (j + 1) < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 hjm) H.mLt
    rw [h1, h110, hP.gh.g111, low_W64, low_W64, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    have := ofNat_eq H.mLt hj4 h
    clear h hj4
    omega
  refine At2.walk hpl hA wk817 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the last id
    have hjm1 : j + 1 = m := of_decide_eq_true (hcnd.symm.trans hc.1)
    obtain ⟨f1, f2, f3⟩ := hfin st' hm
    have hpc' : st'.pc = Host.addrOf (k + c835.i) := hpc
    have hlow : ∀ i < 112, gOf σLast (c817.envAt k g st.data) i = g i := fun i hi ↦
      gOf_below (n := 112) (by decide) hi
    exact .done _ (.inl ⟨hjm1, _, At2.next hA hm hpc' hk0 (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
      (frameAl_carry (A := c817) (B := c835) (g := g) (d := st.data)
        (mA := [(119, 4)]) (mB := []) rfl rfl (by rfl) (by rfl)
        fun q hq ↦ hA.m.bounds q.1 q.2 hq)
      (fun a ha ↦ hcov a ha (B := c835) (mB := [(52, 32), (156, 16)]) rfl rfl (hlow 17 (by decide)))
      { df := f1
        ghosts := fun i hi ↦ (hlow i (by omega)).trans (hP.ghosts i hi)
        rt := f2
        mem := by
          rw [← hjm1]
          exact f3
        keep := fun i hi ↦ (hlow i (by omega)).trans (hP.gh.keep i hi)
        len := by
          rw [← hjm1]
          exact h112 _ rfl }⟩)
  · -- another
    have hlt : j + 1 < m := by
      have := of_decide_eq_false (hcnd.symm.trans hc.1)
      omega
    obtain ⟨f1, f2, f3⟩ := hfin st' hm
    have hpc' : st'.pc = Host.addrOf (k + c823.i) := hpc
    have hlow : ∀ i < 110, gOf σId (c817.envAt k g st.data) i = g i := fun i hi ↦
      gOf_below (n := 110) (by decide) hi
    have h111 : gOf σId (c817.envAt k g st.data) 111 = g 111 := gOf_off rfl
    have h110' : gOf σId (c817.envAt k g st.data) 110 = BitVec.ofNat 64 (4 * (j + 1)) := h110
    have hs : gOf σId (c817.envAt k g st.data) 113 = ip + BitVec.ofNat 64 (4 * (j + 1)) := by
      show BinOp.apply .add .W64 (g 88)
        ((Sym.bin .add .W64 (.lit 4) (.var 110)).eval (c817.envAt k g st.data)) = _
      rw [h110, hP.gh.g88]
      simp only [BinOp.apply, low_W64, ext_W64]
    obtain ⟨σ1, hrt1⟩ := f2
    obtain ⟨w1, w2, w3, -⟩ := slot_heap hrt1 H.ipB (o := 4 * (j + 1)) (n := 4)
      (show 4 * (j + 1) + 4 ≤ 4 * icap by omega) (by decide)
    have w1' : NoWrap (gOf σId (c817.envAt k g st.data) 113) 4 := by rw [hs]; exact w1
    have w2' : Mapped st'.data.dmem (gOf σId (c817.envAt k g st.data) 113) 4 := by rw [hs]; exact w2
    have w3' : ∀ i < 4, c.fr.Heapish (gOf σId (c817.envAt k g st.data) 113 + BitVec.ofNat 64 i) := by
      rw [hs]; exact w3
    have hba : (c823.envAt k (gOf σId (c817.envAt k g st.data)) st'.data).base 12 =
        gOf σId (c817.envAt k g st.data) 113 := Env.base_eq rfl
    exact .done _ (.inr ⟨hlt, _, At2.next hA hm hpc' hk1
      (fresh_blk he hl (A := c817) (B := c823) (more := [(119, 4)]) rfl rfl hA (w := 113) (n := 4) rfl rfl
        (rs2_gOf (by decide)) (by decide) w1' w2' w3')
      (both_ok (by
        rw [hba, hs]
        show gOf σId (c817.envAt k g st.data) 88 + gOf σId (c817.envAt k g st.data) 110 = _
        rw [h110', hlow 88 (by decide), hP.gh.g88]))
      (frameAl_carry (A := c817) (B := c823) (g := g) (d := st.data)
        (mA := [(119, 4)]) (mB := [(113, 4)]) rfl rfl (by rfl) (by rfl)
        fun q hq ↦ hA.m.bounds q.1 q.2 hq)
      (fun a ha ↦ hcov a ha (B := c823) (mB := [(52, 32), (156, 16), (113, 4)]) rfl rfl (hlow 17 (by decide)))
      { df := f1
        ghosts := fun i hi ↦ (hlow i (by omega)).trans (hP.ghosts i hi)
        rt := ⟨σ1, hrt1⟩
        mem := f3
        gh :=
          { keep := fun i hi ↦ (hlow i hi).trans (hP.gh.keep i hi)
            g70 := (hlow 70 (by decide)).trans hP.gh.g70
            g72 := (hlow 72 (by decide)).trans hP.gh.g72
            g74 := (hlow 74 (by decide)).trans hP.gh.g74
            g88 := (hlow 88 (by decide)).trans hP.gh.g88
            g110 := h110'
            g111 := h111.trans hP.gh.g111
            g112 := h112 _ rfl }
        lt := hlt
        slot := hs }⟩)

/-- **The ids' loop**, from id `j` (823) to the end (835), `r` more after it. -/
theorem ids_loop (hpl : Placed code k) (he : Entry c) (hl : EoLabs c) (H : IdsH c bl ip gp hp m n l0 icap cap x v M) :
    ∀ (r j : Nat) (g : Nat → BitVec 64) (st : MachineState), j + r + 1 = m →
      AtD k c D c823 (PId c g0 g1 bl ip gp hp m n l0 j (M j)) g st →
      Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtD k c D c835 (PIdsE c g0 g1 bl (l0 + m) (M m)) g' st') st := by
  intro r
  induction r with
  | zero =>
    intro j g st hj hA
    have push : ∀ g st, AtD k c D c817 (PPush c g0 g1 bl ip gp hp m n l0 j (v j) (M j)) g st →
        Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtD k c D c835 (PIdsE c g0 g1 bl (l0 + m) (M m)) g' st') st :=
      fun g st h ↦ (c817_step hpl he hl H h).mono fun _ h ↦ h.elim And.right fun ⟨h1, _⟩ ↦ absurd h1 (by omega)
    exact (c823_step hpl he hl H hA).bind fun st1 h ↦ h.elim (fun ⟨g', h1⟩ ↦ push g' st1 h1) fun ⟨_, h1⟩ ↦
      (c831_step hpl he hl H h1).bind fun st2 ⟨g', h2⟩ ↦ push g' st2 h2
  | succ r ih =>
    intro j g st hj hA
    have push : ∀ g st, AtD k c D c817 (PPush c g0 g1 bl ip gp hp m n l0 j (v j) (M j)) g st →
        Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtD k c D c835 (PIdsE c g0 g1 bl (l0 + m) (M m)) g' st') st :=
      fun g st h ↦ (c817_step hpl he hl H h).bind fun st1 h ↦ h.elim (fun h1 ↦ .done _ h1.2)
        fun ⟨_, g', h1⟩ ↦ ih (j + 1) g' st1 (by omega) h1
    exact (c823_step hpl he hl H hA).bind fun st1 h ↦ h.elim (fun ⟨g', h1⟩ ↦ push g' st1 h1) fun ⟨_, h1⟩ ↦
      (c831_step hpl he hl H h1).bind fun st2 ⟨g', h2⟩ ↦ push g' st2 h2

omit [Host] in
theorem shl2 {m : Nat} (h : 4 * m < 2 ^ 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 m) (BitVec.ofNat 64 2) = BitVec.ofNat 64 (4 * m) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 2) = 2 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : m < 2 ^ 64), Nat.mul_comm]

/-- **800's step**: no id, to 835; else to the first (823). `reserve` is dead: the buffer has room. -/
theorem c800_step (hpl : Placed code k) (he : Entry c) (hl : EoLabs c) {P : (Nat → BitVec 64) → MachineData → Prop}
    (hM0 : HeldM c bl (M 0)) (hcap : cap < 2 ^ 62) (hroom : l0 + m ≤ cap)
    (H : m ≠ 0 → IdsH c bl ip gp hp m n l0 icap cap x v M) (h66 : g 66 = BitVec.ofNat 64 l0)
    (h69 : g 69 = BitVec.ofNat 64 cap) (h70 : g 70 = hp) (h72 : g 72 = gp) (h74 : g 74 = BitVec.ofNat 64 n)
    (h88 : g 88 = ip) (h89 : g 89 = BitVec.ofNat 64 m) (hA : AtD k c D c800 P g st)
    (hP : PAft c g0 bl (M 0) g st.data) :
    Eventually (step1 Host.exe) (fun st' ↦
      (m = 0 ∧ ∃ g', AtD k c D c835 (PIdsE c g0 g bl (l0 + m) (M m)) g' st') ∨
      (m ≠ 0 ∧ ∃ g', AtD k c D c823 (PId c g0 g bl ip gp hp m n l0 0 (M 0)) g' st')) st := by
  have hrs : c800.rs = baseRs ++ [(52, 32), (156, 16)] := rfl
  obtain ⟨hk0, hk1⟩ := ok_c800F
  have hk1 : edgeOk2 σ823 c800 c823 12 wk800.S2 lim0 = true := hk1
  have hm4 : 4 * m < 2 ^ 64 := by omega
  have hm64 : m < 2 ^ 64 := by omega
  have hz := nzE (E := c800.envAt k g st.data) (x := .var 89) h89 hm64
  have hsub : BitVec.ofNat 64 cap - BitVec.ofNat 64 l0 = BitVec.ofNat 64 (cap - l0) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64), Nat.mod_eq_of_lt (by omega : l0 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : cap - l0 < 2 ^ 64)]
    omega
  refine At2.walk hpl hA wk800 ⟨rfl, trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `reserve`: dead
    exfalso
    have h1 : (!(BitVec.ofNat 64 m).ult (BitVec.ofNat 64 (cap - l0)) &&
        !(BitVec.ofNat 64 m == BitVec.ofNat 64 (cap - l0))) = true := by
      have h0 : (!(low .W64 (g 89)).ult (low .W64 (BinOp.apply .sub .W64 (g 69) (g 66))) &&
          !(low .W64 (g 89) == low .W64 (BinOp.apply .sub .W64 (g 69) (g 66)))) = true := hc.1
      simp only [BinOp.apply, low_W64, ext_W64] at h0
      rwa [h89, h69, h66, hsub] at h0
    have hle : m ≤ cap - l0 := by omega
    rcases Nat.lt_or_eq_of_le hle with h | h
    · have h2 : (BitVec.ofNat 64 m).ult (BitVec.ofNat 64 (cap - l0)) = true := by
        unfold BitVec.ult
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm64,
          Nat.mod_eq_of_lt (by omega : cap - l0 < 2 ^ 64)]
        exact decide_eq_true h
      rw [h2] at h1
      exact absurd (show false = true from h1) (by decide)
    · rw [← h, beq_self_eq_true, Bool.not_true, Bool.and_false] at h1
      exact absurd h1 (by decide)
  · -- no id
    have h0 : m = 0 := of_decide_eq_true (hz.symm.trans hc.1)
    have hpc' : st'.pc = Host.addrOf (k + c835.i) := hpc
    have hlow : ∀ i < 112, gOf [(112, .var 66)] (c800.envAt k g st.data) i = g i := fun i hi ↦
      gOf_below (n := 112) (by decide) hi
    have hL : PAft c g0 bl (M 0) (gOf [(112, .var 66)] (c800.envAt k g st.data)) st'.data :=
      hP.leaf he hrs hA hM0 hm (edgeOk2_within hk0) fun i hi ↦ hlow i (by omega)
    refine .done _ (.inl ⟨h0, _, At2.next hA hm hpc' hk0 (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
      (frameAl_carry (A := c800) (B := c835) (g := g) (d := st.data)
        (mA := []) (mB := []) rfl rfl (by rfl) (by rfl)
        fun q hq ↦ hA.m.bounds q.1 q.2 hq)
      (frame_covD (A := c800) (B := c835) (mA := [(52, 32), (156, 16)]) (mB := [(52, 32), (156, 16)])
        rfl rfl rfl rfl (by rfl))
      { toPAft := ?_
        keep := fun i hi ↦ hlow i (by omega)
        len := ?_ }⟩)
    · rw [h0]
      exact hL
    · rw [h0]
      exact h66
  · -- the first id
    have h0 : m ≠ 0 := of_decide_eq_false (hz.symm.trans hc.1)
    have hH := H h0
    have hmLe := hH.mLe
    have hpc' : st'.pc = Host.addrOf (k + c823.i) := hpc
    have hlow : ∀ i < 110, gOf σ823 (c800.envAt k g st.data) i = g i := fun i hi ↦
      gOf_below (n := 110) (by decide) hi
    have hL : PAft c g0 bl (M 0) (gOf σ823 (c800.envAt k g st.data)) st'.data :=
      hP.leaf he hrs hA hM0 hm (edgeOk2_within hk1) fun i hi ↦ hlow i (by omega)
    obtain ⟨σ1, hrt⟩ := hL.rt
    have hs : gOf σ823 (c800.envAt k g st.data) 113 = ip + BitVec.ofNat 64 (4 * 0) := by
      show BinOp.apply .add .W64 (g 88) (BitVec.ofNat 64 0) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [h88]
    obtain ⟨w1, w2, w3, -⟩ := slot_heap hrt hH.ipB (o := 4 * 0) (n := 4)
      (show 4 * 0 + 4 ≤ 4 * icap by omega) (by decide)
    have w1' : NoWrap (gOf σ823 (c800.envAt k g st.data) 113) 4 := by rw [hs]; exact w1
    have w2' : Mapped st'.data.dmem (gOf σ823 (c800.envAt k g st.data) 113) 4 := by rw [hs]; exact w2
    have w3' : ∀ i < 4, c.fr.Heapish (gOf σ823 (c800.envAt k g st.data) 113 + BitVec.ofNat 64 i) := by
      rw [hs]; exact w3
    have hba : (c823.envAt k (gOf σ823 (c800.envAt k g st.data)) st'.data).base 12 =
        gOf σ823 (c800.envAt k g st.data) 113 := Env.base_eq rfl
    exact .done _ (.inr ⟨h0, _, At2.next hA hm hpc' hk1
      (fresh_blk he hl (A := c800) (B := c823) (more := []) rfl rfl hA (w := 113) (n := 4) rfl rfl
        (rs2_gOf (by decide)) (by decide) w1' w2' w3')
      (both_ok (by
        rw [hba, hs]
        show gOf σ823 (c800.envAt k g st.data) 88 + BitVec.ofNat 64 0 = _
        rw [hlow 88 (by decide), h88]))
      (frameAl_carry (A := c800) (B := c823) (g := g) (d := st.data)
        (mA := []) (mB := [(113, 4)]) rfl rfl (by rfl) (by rfl)
        fun q hq ↦ hA.m.bounds q.1 q.2 hq)
      (frame_covD (A := c800) (B := c823) (mA := [(52, 32), (156, 16)])
        (mB := [(52, 32), (156, 16), (113, 4)]) rfl rfl rfl rfl (by rfl))
      { toPAft := hL
        gh :=
          { keep := hlow
            g70 := (hlow 70 (by decide)).trans h70
            g72 := (hlow 72 (by decide)).trans h72
            g74 := (hlow 74 (by decide)).trans h74
            g88 := (hlow 88 (by decide)).trans h88
            g110 := rfl
            g111 := (congrArg (fun y ↦ BinOp.apply .shl .W64 y (BitVec.ofNat 64 2)) h89).trans (shl2 hm4)
            g112 := h66 }
        lt := Nat.pos_of_ne_zero h0
        slot := hs }⟩)

/-- **All of a part's ids**, from 800 to 835. -/
theorem ids_all (hpl : Placed code k) (he : Entry c) (hl : EoLabs c) {P : (Nat → BitVec 64) → MachineData → Prop}
    (hM0 : HeldM c bl (M 0)) (hcap : cap < 2 ^ 62) (hroom : l0 + m ≤ cap)
    (H : m ≠ 0 → IdsH c bl ip gp hp m n l0 icap cap x v M) (h66 : g 66 = BitVec.ofNat 64 l0)
    (h69 : g 69 = BitVec.ofNat 64 cap) (h70 : g 70 = hp) (h72 : g 72 = gp) (h74 : g 74 = BitVec.ofNat 64 n)
    (h88 : g 88 = ip) (h89 : g 89 = BitVec.ofNat 64 m) (hA : AtD k c D c800 P g st)
    (hP : PAft c g0 bl (M 0) g st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtD k c D c835 (PIdsE c g0 g bl (l0 + m) (M m)) g' st') st :=
  (c800_step hpl he hl hM0 hcap hroom H h66 h69 h70 h72 h74 h88 h89 hA hP).bind fun st1 h ↦
    h.elim (fun h1 ↦ .done _ h1.2) fun ⟨h0, g', h1⟩ ↦
      ids_loop hpl he hl (H h0) (m - 1) 0 g' st1 (by omega) h1

#guard_axioms ids_all

end

end ProverX64V3Clmul.Execute.ExecOnce
