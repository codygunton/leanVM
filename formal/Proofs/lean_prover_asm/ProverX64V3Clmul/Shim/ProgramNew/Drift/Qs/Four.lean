module

public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.Halves

/-!
# The small sort from 8 entries: each half's first four

The first four entries of each half go through a four-entry network: two comparisons order each pair, two more the
pairs' lesser and greater entries (`net_eval`: the addresses the code computes are the entries' that `Net` names),
the last one the two between. `s8_run`, from `s8` to `bm`: both networks (`s8_step`, `n1_step`), the eight entries
copied into the scratch (`n2_step`), then the insertions.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort
open ProverX64V3Clmul.Isa.FieldKClosure04
open ProverX64V3Clmul.Shim.ProgramNew.Coll (Ent)
open Kit (Base Hv)

set_option Elab.async false

@[expose] public section

/-! ## The network's values -/

section
variable [Kraken.Labels] {E : Env}

theorem oBitT (c : SBool) : (shl5w (.un .trunc .W32 (bitS c))).eval E =
    BitVec.ofNat 64 (32 * if c.eval E = true then 1 else 0) := by
  show BinOp.apply .shl .W32 (UnOp.apply .trunc .W32 (BinOp.apply .merge .W8 (BitVec.ofNat 64 0)
    (if c.eval E = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))) (BitVec.ofNat 64 5) = _
  cases c.eval E <;> decide

theorem oBitX (c : SBool) : (shl5w (.bin .xor .W32 (bitS c) (.lit 3))).eval E =
    BitVec.ofNat 64 (32 * if c.eval E = true then 2 else 3) := by
  show BinOp.apply .shl .W32 (BinOp.apply .xor .W32 (BinOp.apply .merge .W8 (BitVec.ofNat 64 0)
    (if c.eval E = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 5) = _
  cases c.eval E <;> decide

/-- An indexed key. -/
theorem loadx_key {r o i n : Nat} {x : Sym} (hx : x.eval E = BitVec.ofNat 64 (32 * i)) (hi : i < 4)
    (h : o + 32 * i = n) : (Sym.loadx r o x 8).eval E = E.load r n 8 := by
  show E.load r (o + (x.eval E).toNat) 8 = _
  rw [hx, ofNat_toNat' (by omega), h]

/-- **The network's comparisons on the keys `K`** at the byte `24` of region `r`'s four entries: the four addresses
are of entries that `Net` names. -/
theorem net_eval {r : Nat} {K : Nat → Nat} (hK : ∀ i < 4, E.load r (32 * i + 24) 8 = BitVec.ofNat 64 (K i))
    (hK64 : ∀ i < 4, K i < 2 ^ 64) {b : BitVec 64} {sa sb sc sd : Sym} (ha : sa.eval E = b + (oA r).eval E)
    (hb : sb.eval E = b + (oB r).eval E) (hc : sc.eval E = b + ((oC r).eval E + BitVec.ofNat 64 64))
    (hd : sd.eval E = b + (oD r).eval E) : ∃ q0 q1 q2 q3, Net K q0 q1 q2 q3 ∧
      (net0 r sa sc).eval E = b + BitVec.ofNat 64 (32 * q0) ∧
      (net1 r sa sb sc).eval E = b + BitVec.ofNat 64 (32 * q1) ∧
      (net2 r sb sc sd).eval E = b + BitVec.ofNat 64 (32 * q2) ∧
      (net3 r sb sd).eval E = b + BitVec.ofNat 64 (32 * q3) := by
  have hA : (ltA r).eval E = decide (K 1 < K 0) := lt_vals (hK 1 (by decide)) (hK 0 (by decide)) (hK64 1 (by decide))
    (hK64 0 (by decide))
  have hB : (ltB r).eval E = decide (K 3 < K 2) := lt_vals (hK 3 (by decide)) (hK 2 (by decide)) (hK64 3 (by decide))
    (hK64 2 (by decide))
  have vA : (oA r).eval E = BitVec.ofNat 64 (32 * if (ltA r).eval E = true then 1 else 0) := oBit _
  have vB : (oB r).eval E = BitVec.ofNat 64 (32 * if (ltA r).eval E = true then 0 else 1) := by
    refine (oBit _).trans ?_
    rw [ev_not]
    cases (ltA r).eval E <;> rfl
  have vC : (oC r).eval E = BitVec.ofNat 64 (32 * if (ltB r).eval E = true then 1 else 0) := oBitT _
  have vD : (oD r).eval E = BitVec.ofNat 64 (32 * if (ltB r).eval E = true then 2 else 3) := oBitX _
  have hC : (ltC r).eval E = decide (K (if (ltB r).eval E = true then 3 else 2) <
      K (if (ltA r).eval E = true then 1 else 0)) := by
    refine lt_vals (E := E) ?_ ?_ (hK64 _ (by split <;> decide)) (hK64 _ (by split <;> decide))
    · refine (loadx_key vC (by split <;> decide) ?_).trans (hK _ (by split <;> decide))
      cases (ltB r).eval E <;> rfl
    · refine (loadx_key vA (by split <;> decide) ?_).trans (hK _ (by split <;> decide))
      cases (ltA r).eval E <;> rfl
  have hD : (ltD r).eval E = decide (K (if (ltB r).eval E = true then 2 else 3) <
      K (if (ltA r).eval E = true then 0 else 1)) := by
    refine lt_vals (E := E) ?_ ?_ (hK64 _ (by split <;> decide)) (hK64 _ (by split <;> decide))
    · refine (loadx_key vD (by split <;> decide) ?_).trans (hK _ (by split <;> decide))
      cases (ltB r).eval E <;> rfl
    · refine (loadx_key vB (by split <;> decide) ?_).trans (hK _ (by split <;> decide))
      cases (ltA r).eval E <;> rfl
  have hN := net_of hA hB hC hD
  have ea : sa.eval E = b + BitVec.ofNat 64 (32 * if (ltA r).eval E = true then 1 else 0) := ha.trans (by rw [vA])
  have eb : sb.eval E = b + BitVec.ofNat 64 (32 * if (ltA r).eval E = true then 0 else 1) := hb.trans (by rw [vB])
  have ec : sc.eval E = b + BitVec.ofNat 64 (32 * if (ltB r).eval E = true then 3 else 2) := by
    rw [hc, vC]
    cases (ltB r).eval E <;> exact congrArg (b + ·) (by decide)
  have ed : sd.eval E = b + BitVec.ofNat 64 (32 * if (ltB r).eval E = true then 2 else 3) := hd.trans (by rw [vD])
  refine ⟨_, _, _, _, hN, ?_, ?_, ?_, ?_⟩
  · show (if (ltC r).eval E = true then sc.eval E else sa.eval E) = _
    rw [ea, ec]
    cases (ltC r).eval E <;> rfl
  · show (if (ltC r).eval E = true then sa.eval E else if (ltD r).eval E = true then sc.eval E else sb.eval E) = _
    rw [ea, eb, ec]
    cases (ltC r).eval E <;> cases (ltD r).eval E <;> rfl
  · show (if (ltD r).eval E = true then sd.eval E else if (ltC r).eval E = true then sb.eval E else sc.eval E) = _
    rw [eb, ec, ed]
    cases (ltC r).eval E <;> cases (ltD r).eval E <;> rfl
  · show (if (!(ltD r).eval E) = true then sd.eval E else sb.eval E) = _
    rw [eb, ed]
    cases (ltD r).eval E <;> rfl

end

/-! ## The facts -/

/-- **The facts at `s8`.** -/
def PS8 (m0 : MachineData) (xs A cur B : List Ent) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Sm m0 xs A cur B g ∧ 8 ≤ cur.length ∧ Slc m0 A cur B d.dmem

/-- The entry `p` of `cur`, its address. -/
def eAt (m0 : MachineData) (A : List Ent) (p : Nat) : BitVec 64 :=
  reg m0 .rdi + BitVec.ofNat 64 (32 * (A.length + p))

/-- **The facts at `n1`**: the first half's network but its last comparison. -/
def PN1 (m0 : MachineData) (xs A cur B : List Ent) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Sm m0 xs A cur B g ∧ 8 ≤ cur.length ∧ Slc m0 A cur B d.dmem ∧ g 23 = eAt m0 A (cur.length / 2) ∧
    ∃ q0 q1 q2 q3, Net (fun i => kv cur (0 + i)) q0 q1 q2 q3 ∧ g 25 = eAt m0 A q0 ∧ g 26 = eAt m0 A q1 ∧
      g 27 = eAt m0 A q2 ∧ g 28 = eAt m0 A q3

/-- **The facts at `n2`**: the first half's four positions `[p0, p1, p2, p3]` sorted, the first two in the scratch,
the third's entry in YMM0; the second half's network but its last comparison. -/
def PN2 (m0 : MachineData) (xs A cur B : List Ent) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Sm m0 xs A cur B g ∧ 8 ≤ cur.length ∧ Slc m0 A cur B d.dmem ∧
    g 24 = reg m0 .rdx + BitVec.ofNat 64 (32 * (cur.length / 2)) ∧
    (∃ p0 p1 p2 p3, Run cur 0 4 [p0, p1, p2, p3] ∧ Pos m0 cur d.dmem 0 [p0, p1] ∧ p2 < cur.length ∧
      g 30 = BitVec.ofNat 64 (ent cur p2).1 ∧ g 31 = BitVec.ofNat 64 (ent cur p2).2.1 ∧
      g 32 = BitVec.ofNat 64 (ent cur p2).2.2.1 ∧ g 33 = BitVec.ofNat 64 (ent cur p2).2.2.2 ∧ p3 < 4 ∧
      g 28 = eAt m0 A p3) ∧
    ∃ q0 q1 q2 q3, Net (fun i => kv cur (cur.length / 2 + i)) q0 q1 q2 q3 ∧
      g 34 = eAt m0 A (cur.length / 2 + q0) ∧ g 35 = eAt m0 A (cur.length / 2 + q1) ∧
      g 36 = eAt m0 A (cur.length / 2 + q2) ∧ g 37 = eAt m0 A (cur.length / 2 + q3)

theorem frameCut_s8 : FrameCut s8 := ⟨rfl, fun _ hq => List.mem_singleton.mp hq⟩
theorem frameCut_n1 : FrameCut n1 := ⟨rfl, fun _ hq => List.mem_singleton.mp hq⟩
theorem frameCut_n2 : FrameCut n2 := ⟨rfl, fun _ hq => List.mem_singleton.mp hq⟩

/-- Windows of single entries of `cur`, at the positions `ps`, all different. -/
theorem entWins_dis (a : Nat) {ps : List Nat} (h : ps.Pairwise (· ≠ ·)) :
    (ps.map fun p => (⟨false, 32 * (a + p), 32⟩ : Win)).Pairwise Win.Dis := by
  rw [List.pairwise_map]
  refine h.imp fun {i j} hij => .inr ?_
  show 32 * (a + i) + 32 ≤ 32 * (a + j) ∨ 32 * (a + j) + 32 ≤ 32 * (a + i)
  omega

/-- Windows of `cur`'s entries and of the scratch's, each kind apart. -/
theorem wins_app {l r : List Win} (hl : l.Pairwise Win.Dis) (hr : r.Pairwise Win.Dis) (h1 : ∀ w ∈ l, w.scr = false)
    (h2 : ∀ w ∈ r, w.scr = true) : (l ++ r).Pairwise Win.Dis :=
  List.pairwise_append.mpr ⟨hl, hr, fun a ha b hb => .inl (by rw [h1 a ha, h2 b hb]; decide)⟩

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {xs A cur B : List Ent} {rm : List (BitVec 64 × Nat)}
  {m0 : MachineData} {k : Nat}

/-- **The network's addresses in the slice**, from the four entries at `o`. -/
theorem net_at {E : Env} {r n o : Nat} {b : BitVec 64} (hsl : Slc m0 A cur B E.mem0) (ho : o + 4 ≤ cur.length)
    (hr : E.regions[r]? = some (b, n)) (hb : b = eAt m0 A o) {sa sb sc sd : Sym} (ha : sa.eval E = b + (oA r).eval E)
    (hb' : sb.eval E = b + (oB r).eval E) (hc : sc.eval E = b + ((oC r).eval E + BitVec.ofNat 64 64))
    (hd : sd.eval E = b + (oD r).eval E) : ∃ q0 q1 q2 q3, Net (fun i => kv cur (o + i)) q0 q1 q2 q3 ∧
      (net0 r sa sc).eval E = eAt m0 A (o + q0) ∧ (net1 r sa sb sc).eval E = eAt m0 A (o + q1) ∧
      (net2 r sb sc sd).eval E = eAt m0 A (o + q2) ∧ (net3 r sb sd).eval E = eAt m0 A (o + q3) := by
  have hK : ∀ i < 4, E.load r (32 * i + 24) 8 = BitVec.ofNat 64 (kv cur (o + i)) := fun i hi => by
    refine key_eval hr (o := 32 * i) ?_
    have h := hsl.ent (p := o + i) (by omega)
    rwa [← add_c' (b := 32 * (A.length + (o + i))) (c := 32 * i) hb (by omega)] at h
  obtain ⟨q0, q1, q2, q3, hN, e0, e1, e2, e3⟩ := net_eval hK (fun i hi => hsl.key_lt (by omega)) ha hb' hc hd
  have e : ∀ q, b + BitVec.ofNat 64 (32 * q) = eAt m0 A (o + q) := fun q => add_c' hb (by omega)
  exact ⟨q0, q1, q2, q3, hN, e0.trans (e _), e1.trans (e _), e2.trans (e _), e3.trans (e _)⟩

/-- **From `s8` to `n1`**: the first half's network. -/
theorem s8_step (hp : Placed code k) (hb : Base rt S σ xs rm m0) (hS : F ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 F (Out σ S m0) (Hv m0) s8 (Pq rt σ S m0 s8 (PS8 m0 xs A cur B)) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      At2 k m0 F (Out σ S m0) (Hv m0) n1 (Pq rt σ S m0 n1 (PN1 m0 xs A cur B)) g' st') st := by
  obtain ⟨-, -, -, -, -, hsm, h8, hsl⟩ := hA.p
  have e17 := Kit.base17 hA
  have e18 := got18 hA rfl rfl
  have e3 : g 3 = reg m0 .rdx := hA.fixed.regs .rdx
  have hlen := hsm.len
  have hrm := hsm.room
  have h32 := hsm.n32
  set E := s8.envAt k g st.data with hE
  have hcH : curH.eval E = eAt m0 A (cur.length / 2) := curH_eval (E := E) hsm.c hsm.h (by omega)
  have ecur : curS.eval E = g 20 := rfl
  obtain ⟨q0, q1, q2, q3, hN, v0, v1, v2, v3⟩ := net_at (E := E) (r := 2) (n := 128) (o := 0) hsl (by omega) rfl hsm.c
    (sa := add64 (oA 2) curS) (sb := add64 (oB 2) curS) (sc := add64 (.lit 64) (add64 (oC 2) curS))
    (sd := add64 curS (oD 2)) (by rw [ev_add64, ecur, BitVec.add_comm]) (by rw [ev_add64, ecur, BitVec.add_comm])
    (by
      rw [ev_add64, ev_add64, ecur]
      show BitVec.ofNat 64 64 + _ = _
      ac_rfl)
    (by rw [ev_add64, ecur])
  simp only [Nat.zero_add] at v0 v1 v2 v3
  refine At2.walk hp hA (cuts := cutsS) (jt := jumpTable code) wS8 ⟨trivial, trivial⟩
    ⟨fun s ⟨hm, _, hpc⟩ => .done _ ⟨gOf σN1 E, ?_⟩, trivial⟩
  have hk := leaf_same hb hS hA frameCut_s8 hm wFr.2.2.2.1 0 0 0 0 0 0 fun w hw => absurd hw List.not_mem_nil
  obtain ⟨⟨b0, b1, b2, b3⟩, ⟨n01, n02, n03, n12, n13, n23⟩, -⟩ := id hN
  have hdis : [q0, q1, q2, q3].Pairwise (· ≠ ·) := by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
    omega
  refine leafW hb hS hA frameCut_s8 frameCut_n1 rfl rfl (List.mem_singleton_self _)
    (ws := [⟨false, 32 * (A.length + q0), 32⟩, ⟨false, 32 * (A.length + q1), 32⟩, ⟨false, 32 * (A.length + q2), 32⟩,
      ⟨false, 32 * (A.length + q3), 32⟩, ⟨false, 32 * (A.length + cur.length / 2), 128⟩, ⟨true, 0, 128⟩]) rfl hm hpc
    okS8N1 ?_ (fun w hw => ?_) ?_ (fun p hp => ?_)
    ⟨hsm.ghost rfl rfl rfl, h8, hsl.keep hsm hk, hcH, q0, q1, q2, q3, hN, v0, v1, v2, v3⟩
  · show [(g 17, 152), (g 18, 8), (gOf σN1 E 25, 32), (gOf σN1 E 26, 32), (gOf σN1 E 27, 32), (gOf σN1 E 28, 32),
      (gOf σN1 E 23, 128), (g 3, 128)] = _
    rw [show gOf σN1 E 25 = _ from v0, show gOf σN1 E 26 = _ from v1, show gOf σN1 E 27 = _ from v2,
      show gOf σN1 E 28 = _ from v3, show gOf σN1 E 23 = _ from hcH, e17, e18, e3,
      show reg m0 .rdx = reg m0 .rdx + BitVec.ofNat 64 0 from (BitVec.add_zero _).symm]
    rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.succ_pos _, by show 32 * (A.length + q0) + 32 ≤ 32 * xs.length; omega⟩
    · exact ⟨Nat.succ_pos _, by show 32 * (A.length + q1) + 32 ≤ 32 * xs.length; omega⟩
    · exact ⟨Nat.succ_pos _, by show 32 * (A.length + q2) + 32 ≤ 32 * xs.length; omega⟩
    · exact ⟨Nat.succ_pos _, by show 32 * (A.length + q3) + 32 ≤ 32 * xs.length; omega⟩
    · exact ⟨Nat.succ_pos _, by show 32 * (A.length + cur.length / 2) + 128 ≤ 32 * xs.length; omega⟩
    · exact ⟨Nat.succ_pos _, by show 0 + 128 ≤ 32 * (reg m0 .rcx).toNat; omega⟩
  · refine wins_app (l := [⟨false, 32 * (A.length + q0), 32⟩, ⟨false, 32 * (A.length + q1), 32⟩,
      ⟨false, 32 * (A.length + q2), 32⟩, ⟨false, 32 * (A.length + q3), 32⟩,
      ⟨false, 32 * (A.length + cur.length / 2), 128⟩]) (r := [⟨true, 0, 128⟩]) ?_ (List.pairwise_singleton _ _)
      (fun w hw => ?_) fun w hw => by rw [List.mem_singleton.mp hw]
    · refine (List.pairwise_append (l₁ := [_, _, _, _]) (l₂ := [_])).mpr ⟨entWins_dis A.length hdis,
        List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      rw [List.mem_singleton.mp hb]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      refine .inr (.inl ?_)
      rcases ha with rfl | rfl | rfl | rfl
      · show 32 * (A.length + q0) + 32 ≤ 32 * (A.length + cur.length / 2); omega
      · show 32 * (A.length + q1) + 32 ≤ 32 * (A.length + cur.length / 2); omega
      · show 32 * (A.length + q2) + 32 ≤ 32 * (A.length + cur.length / 2); omega
      · show 32 * (A.length + q3) + 32 ≤ 32 * (A.length + cur.length / 2); omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> rfl
  · have hal : n1.aliases = [(curH, 6, 0), (.var 3, 7, 0)] := rfl
    rw [hal] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine al0 (j := 23) (n := 128) rfl ?_
      show curH.eval (n1.envAt k (gOf σN1 E) s.data) = curH.eval E
      rw [hcH]
      exact curH_eval hsm.c hsm.h (by omega)
    · exact al0 (j := 3) (n := 128) rfl rfl

/-- **From `n1` to `n2`**: the first half's last comparison, its first two entries copied, the second half's
network. -/
theorem n1_step (hp : Placed code k) (hb : Base rt S σ xs rm m0) (hS : F ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 F (Out σ S m0) (Hv m0) n1 (Pq rt σ S m0 n1 (PN1 m0 xs A cur B)) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      At2 k m0 F (Out σ S m0) (Hv m0) n2 (Pq rt σ S m0 n2 (PN2 m0 xs A cur B)) g' st') st := by
  obtain ⟨-, -, -, -, -, hsm, h8, hsl, e23, p0, p1, p2, p3, hM, e25, e26, e27, e28⟩ := hA.p
  have e17 := Kit.base17 hA
  have e18 := got18 hA rfl rfl
  have e3 : g 3 = reg m0 .rdx + BitVec.ofNat 64 (32 * 0) := (hA.fixed.regs .rdx).trans (BitVec.add_zero _).symm
  have hlen := hsm.len
  have hrm := hsm.room
  have h32 := hsm.n32
  set E := n1.envAt k g st.data with hE
  have hcH : curH.eval E = eAt m0 A (cur.length / 2) := curH_eval (E := E) hsm.c hsm.h (by omega)
  have hsH : scrH.eval E = _ := scrH_eval (E := E) (hA.fixed.regs .rdx) hsm.h (by omega)
  have r2 : E.regions[2]? = some (g 25, 32) := rfl
  have r3 : E.regions[3]? = some (g 26, 32) := rfl
  have r4 : E.regions[4]? = some (g 27, 32) := rfl
  have r7 : E.regions[7]? = some (g 3, 128) := rfl
  obtain ⟨⟨a0, a1, a2, a3⟩, -⟩ := id hM
  have hRun := hM.run (by omega)
  simp only [Nat.zero_add] at hRun
  -- the first half's first three entries
  have x0 := hsl.ent (p := p0) (by omega)
  rw [show reg m0 .rdi + BitVec.ofNat 64 (32 * (A.length + p0)) = g 25 from e25.symm] at x0
  have x1 := hsl.ent (p := p1) (by omega)
  rw [show reg m0 .rdi + BitVec.ofNat 64 (32 * (A.length + p1)) = g 26 from e26.symm] at x1
  have x2 := hsl.ent (p := p2) (by omega)
  rw [show reg m0 .rdi + BitVec.ofNat 64 (32 * (A.length + p2)) = g 27 from e27.symm] at x2
  have hM' : ltM.eval E = decide (kv cur p2 < kv cur p1) :=
    lt_vals (key_eval r4 (at0 x2)) (key_eval r3 (at0 x1)) (entW x2).2.2.2 (entW x1).2.2.2
  have vL := ites_eval (c := ltM) (lds_eval r4 (at0 x2)) (lds_eval r3 (at0 x1))
  have vR := ites_eval (c := ltM) (lds_eval r3 (at0 x1)) (lds_eval r4 (at0 x2))
  have pick : ∀ i j : Nat, (if ltM.eval E = true then ent cur i else ent cur j) =
      ent cur (if kv cur p2 < kv cur p1 then i else j) := fun i j => by
    rw [hM']
    by_cases h : kv cur p2 < kv cur p1 <;> simp only [h, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
  rw [pick] at vL vR
  set u1 := if kv cur p2 < kv cur p1 then p2 else p1 with hu1
  set u2 := if kv cur p2 < kv cur p1 then p1 else p2 with hu2
  have hu1' : u1 < 4 := by rw [hu1]; split <;> assumption
  have hu2' : u2 < 4 := by rw [hu2]; split <;> assumption
  obtain ⟨q0, q1, q2, q3, hN, v0, v1, v2, v3⟩ := net_at (E := E) (r := 6) (n := 128) (o := cur.length / 2) hsl
    (by omega) rfl e23 (sa := add64 curH (oA 6)) (sb := add64 curH (oB 6))
    (sc := add64 (.lit 64) (add64 (oC 6) curH)) (sd := add64 curH (oD 6)) (by rw [ev_add64, hcH, e23])
    (by rw [ev_add64, hcH, e23])
    (by
      rw [ev_add64, ev_add64, hcH, e23]
      show BitVec.ofNat 64 64 + _ = _
      ac_rfl)
    (by rw [ev_add64, hcH, e23])
  refine At2.walk hp hA (cuts := cutsS) (jt := jumpTable code) wN1 ⟨trivial, trivial⟩
    ⟨fun s ⟨hm, _, hpc⟩ => .done _ ⟨gOf σN2 E, ?_⟩, trivial⟩
  have hk := leaf_same hb hS hA frameCut_n1 hm wN1_put.2.2 0 0 (32 * 0) (32 * 0 + 64) 0 0 fun w hw => by
    obtain rfl := List.mem_singleton.mp hw
    exact lim_s (o := 32 * 0) (sz := 128) (by show some (g 3, 128) = _; rw [e3]) (by omega) (.inl (by omega))
  have y0 := ent_put hm r7 (by omega) wN1_put.1 (lds_eval r2 (at0 x0)) (entW x0)
  rw [add_c' (b := 32 * (0 + 0)) e3 (by omega)] at y0
  have y1 := ent_put hm r7 (by omega) wN1_put.2.1 vL (entW (hsl.ent (p := u1) (by omega)))
  rw [add_c' (b := 32 * (0 + 1)) e3 (by omega)] at y1
  obtain ⟨⟨b0, b1, b2, b3⟩, ⟨n01, n02, n03, n12, n13, n23⟩, -⟩ := id hN
  have hdis : [p3, cur.length / 2 + q0, cur.length / 2 + q1, cur.length / 2 + q2, cur.length / 2 + q3].Pairwise
      (· ≠ ·) := by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
    omega
  refine leafW hb hS hA frameCut_n1 frameCut_n2 rfl rfl (List.mem_singleton_self _)
    (ws := [⟨false, 32 * (A.length + p3), 32⟩, ⟨false, 32 * (A.length + (cur.length / 2 + q0)), 32⟩,
      ⟨false, 32 * (A.length + (cur.length / 2 + q1)), 32⟩, ⟨false, 32 * (A.length + (cur.length / 2 + q2)), 32⟩,
      ⟨false, 32 * (A.length + (cur.length / 2 + q3)), 32⟩, ⟨true, 32 * 0, 128⟩,
      ⟨true, 32 * (cur.length / 2), 128⟩]) rfl hm hpc okN1N2 ?_ (fun w hw => ?_) ?_ (fun p hp => ?_)
    ⟨hsm.ghost rfl rfl rfl, h8, hsl.keep hsm hk, hsH,
      ⟨p0, u1, u2, p3, hRun, ((pos_nil 0).snoc (q := p0) y0).snoc (q := u1) y1, by omega, vR.1, vR.2.1, vR.2.2.1,
        vR.2.2.2, a3, e28⟩, q0, q1, q2, q3, hN, v0, v1, v2, v3⟩
  · show [(g 17, 152), (g 18, 8), (g 28, 32), (gOf σN2 E 34, 32), (gOf σN2 E 35, 32), (gOf σN2 E 36, 32),
      (gOf σN2 E 37, 32), (g 3, 128), (gOf σN2 E 24, 128)] = _
    rw [show gOf σN2 E 34 = _ from v0, show gOf σN2 E 35 = _ from v1, show gOf σN2 E 36 = _ from v2,
      show gOf σN2 E 37 = _ from v3, show gOf σN2 E 24 = _ from hsH, e17, e18, e28, e3]
    rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.succ_pos _, by show 32 * (A.length + p3) + 32 ≤ 32 * xs.length; omega⟩
    · exact ⟨Nat.succ_pos _, by show 32 * (A.length + (cur.length / 2 + q0)) + 32 ≤ 32 * xs.length; omega⟩
    · exact ⟨Nat.succ_pos _, by show 32 * (A.length + (cur.length / 2 + q1)) + 32 ≤ 32 * xs.length; omega⟩
    · exact ⟨Nat.succ_pos _, by show 32 * (A.length + (cur.length / 2 + q2)) + 32 ≤ 32 * xs.length; omega⟩
    · exact ⟨Nat.succ_pos _, by show 32 * (A.length + (cur.length / 2 + q3)) + 32 ≤ 32 * xs.length; omega⟩
    · exact ⟨Nat.succ_pos _, by show 32 * 0 + 128 ≤ 32 * (reg m0 .rcx).toNat; omega⟩
    · exact ⟨Nat.succ_pos _, by show 32 * (cur.length / 2) + 128 ≤ 32 * (reg m0 .rcx).toNat; omega⟩
  · refine wins_app (l := [⟨false, 32 * (A.length + p3), 32⟩, ⟨false, 32 * (A.length + (cur.length / 2 + q0)), 32⟩,
      ⟨false, 32 * (A.length + (cur.length / 2 + q1)), 32⟩, ⟨false, 32 * (A.length + (cur.length / 2 + q2)), 32⟩,
      ⟨false, 32 * (A.length + (cur.length / 2 + q3)), 32⟩])
      (r := [⟨true, 32 * 0, 128⟩, ⟨true, 32 * (cur.length / 2), 128⟩]) (entWins_dis A.length hdis)
      (List.pairwise_pair.mpr (.inr (.inl ?_))) (fun w hw => ?_) fun w hw => ?_
    · show 32 * 0 + 128 ≤ 32 * (cur.length / 2)
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> rfl
  · have hal : n2.aliases = [(.var 3, 7, 0), (scrH, 8, 0)] := rfl
    rw [hal] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact al0 (j := 3) (n := 128) rfl rfl
    · refine al0 (j := 24) (n := 128) rfl ?_
      show scrH.eval (n2.envAt k (gOf σN2 E) s.data) = scrH.eval E
      rw [hsH]
      exact scrH_eval (hA.fixed.regs .rdx) hsm.h (by omega)

/-- **From `n2` to `bm`**: the entries copied, each half's first four sorted; then the insertions. -/
theorem n2_step (hp : Placed code k) (hb : Base rt S σ xs rm m0) (hS : F ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 F (Out σ S m0) (Hv m0) n2 (Pq rt σ S m0 n2 (PN2 m0 xs A cur B)) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      At2 k m0 F (Out σ S m0) (Hv m0) bm (Pq rt σ S m0 bm (PBm m0 xs A cur B)) g' st') st := by
  obtain ⟨-, -, -, -, -, hsm, h8, hsl, e24, ⟨p0, p1, p2, p3, hR, hP, hp2, e30, e31, e32, e33, hp3, e28⟩, q0, q1, q2,
    q3, hN, e34, e35, e36, e37⟩ := hA.p
  have e18 := got18 hA rfl rfl
  have e3 : g 3 = reg m0 .rdx + BitVec.ofNat 64 (32 * 0) := (hA.fixed.regs .rdx).trans (BitVec.add_zero _).symm
  have hlen := hsm.len
  have hrm := hsm.room
  have h32 := hsm.n32
  set E := n2.envAt k g st.data with hE
  have r2 : E.regions[2]? = some (g 28, 32) := rfl
  have r3 : E.regions[3]? = some (g 34, 32) := rfl
  have r4 : E.regions[4]? = some (g 35, 32) := rfl
  have r5 : E.regions[5]? = some (g 36, 32) := rfl
  have r6 : E.regions[6]? = some (g 37, 32) := rfl
  have r7 : E.regions[7]? = some (g 3, 128) := rfl
  have r8 : E.regions[8]? = some (g 24, 128) := rfl
  obtain ⟨⟨a0, a1, a2, a3⟩, -⟩ := id hN
  have hRun := hN.run (by omega)
  have at' : ∀ {y : BitVec 64} {p : Nat}, p < cur.length → y = eAt m0 A p → EntAt E.mem0 y (ent cur p) :=
    fun hp h => by rw [h]; exact hsl.ent hp
  have x3 := at' (by omega) e28
  have z0 := at' (by omega) e34
  have z1 := at' (by omega) e35
  have z2 := at' (by omega) e36
  have z3 := at' (by omega) e37
  have hM' : ltN.eval E = decide (kv cur (cur.length / 2 + q2) < kv cur (cur.length / 2 + q1)) :=
    lt_vals (key_eval r5 (at0 z2)) (key_eval r4 (at0 z1)) (entW z2).2.2.2 (entW z1).2.2.2
  have vL := ites_eval (c := ltN) (lds_eval r5 (at0 z2)) (lds_eval r4 (at0 z1))
  have vR := ites_eval (c := ltN) (lds_eval r4 (at0 z1)) (lds_eval r5 (at0 z2))
  have pick : ∀ i j : Nat, (if ltN.eval E = true then ent cur (cur.length / 2 + i) else ent cur (cur.length / 2 + j)) =
      ent cur (cur.length / 2 + if kv cur (cur.length / 2 + q2) < kv cur (cur.length / 2 + q1) then i else j) :=
    fun i j => by
      rw [hM']
      by_cases h : kv cur (cur.length / 2 + q2) < kv cur (cur.length / 2 + q1) <;>
        simp only [h, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
  rw [pick] at vL vR
  set u1 := if kv cur (cur.length / 2 + q2) < kv cur (cur.length / 2 + q1) then q2 else q1 with hu1
  set u2 := if kv cur (cur.length / 2 + q2) < kv cur (cur.length / 2 + q1) then q1 else q2 with hu2
  have hu1' : u1 < 4 := by rw [hu1]; split <;> assumption
  have hu2' : u2 < 4 := by rw [hu2]; split <;> assumption
  -- the six entries copied
  have put : ∀ {s : MachineState} {Sy : SState}, Match E Sy s.data →
      (PutOk 7 64 [.var 30, .var 31, .var 32, .var 33] Sy = true ∧ PutOk 7 96 (lds 2 0) Sy = true ∧
        PutOk 8 0 (lds 3 0) Sy = true ∧ PutOk 8 32 (ites ltN 5 4) Sy = true ∧ PutOk 8 64 (ites ltN 4 5) Sy = true ∧
        PutOk 8 96 (lds 6 0) Sy = true ∧ writesWithin Sy [(0, 0, F), (7, 64, 128), (8, 0, 128)] = true) →
      Slc m0 A cur B s.data.dmem ∧ Two m0 cur 4 s.data.dmem := by
    intro s Sy hm ⟨w2, w3, v0, v1, v2, v3, hw⟩
    have hk := leaf_same hb hS hA frameCut_n2 hm hw 0 0 64 128 (32 * (cur.length / 2)) (32 * (cur.length / 2) + 128)
      fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact lim_s (o := 32 * 0) (sz := 128) (by show some (g 3, 128) = _; rw [e3]) (by omega) (.inl (by omega))
        · exact lim_s (o := 32 * (cur.length / 2)) (sz := 128) (by show some (g 24, 128) = _; rw [e24]) (by omega)
            (.inr (by omega))
    have t2 := ent_put hm r7 (by omega) w2 (e := ent cur p2) ⟨e30, e31, e32, e33⟩ (entW (hsl.ent hp2))
    rw [add_c' (b := 32 * (0 + 2)) e3 (by omega)] at t2
    have t3 := ent_put hm r7 (by omega) w3 (lds_eval r2 (at0 x3)) (entW x3)
    rw [add_c' (b := 32 * (0 + 3)) e3 (by omega)] at t3
    have f0 := ent_put hm r8 (by omega) v0 (lds_eval r3 (at0 z0)) (entW z0)
    rw [add_c' (b := 32 * (cur.length / 2 + 0)) e24 (by omega)] at f0
    have f1 := ent_put hm r8 (by omega) v1 vL (entW (hsl.ent (p := cur.length / 2 + u1) (by omega)))
    rw [add_c' (b := 32 * (cur.length / 2 + 1)) e24 (by omega)] at f1
    have f2 := ent_put hm r8 (by omega) v2 vR (entW (hsl.ent (p := cur.length / 2 + u2) (by omega)))
    rw [add_c' (b := 32 * (cur.length / 2 + 2)) e24 (by omega)] at f2
    have f3 := ent_put hm r8 (by omega) v3 (lds_eval r6 (at0 z3)) (entW z3)
    rw [add_c' (b := 32 * (cur.length / 2 + 3)) e24 (by omega)] at f3
    have hP' : Pos m0 cur s.data.dmem 0 [p0, p1] :=
      hP.keep hk (by show 0 + 2 ≤ _; omega) fun j _ (hj : j < 32 * (0 + 2)) => by omega
    exact ⟨hsl.keep hsm hk, ⟨_, hR, (hP'.snoc (q := p2) t2).snoc (q := p3) t3⟩, _, hRun,
      ((((pos_nil _).snoc (q := cur.length / 2 + q0) f0).snoc (q := cur.length / 2 + u1) f1).snoc
        (q := cur.length / 2 + u2) f2).snoc (q := cur.length / 2 + q3) f3⟩
  have hcd : (ltS (.lit 4) halfS).eval E = decide (4 < cur.length / 2) :=
    lt_vals (i := 4) (j := cur.length / 2) rfl hsm.h (by omega) (by omega)
  refine At2.walk hp hA (cuts := cutsS) (jt := jumpTable code) wN2 ⟨trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have hc1 : (ltS (.lit 4) halfS).eval E = true := hc.1
    rw [hcd, decide_eq_true_eq] at hc1
    obtain ⟨h1, h3⟩ := put hm wN2_put0
    exact two_ia hp hb hS hA frameCut_n2 e18 hm hpc hsm h1 okN2Ia (by decide) rfl rfl hc1 h3
  · have hc1 : (ltS (.lit 4) halfS).eval E = false := hc.1
    rw [hcd, decide_eq_false_iff_not] at hc1
    obtain ⟨h1, h3⟩ := put hm wN2_put1
    exact two_ih hp hb hS hA frameCut_n2 e18 hm hpc hsm h1 okN2Ih (by decide) (by omega) h3

/-- **From `s8` to `bm`.** -/
theorem s8_run (hp : Placed code k) (hb : Base rt S σ xs rm m0) (hS : F ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 F (Out σ S m0) (Hv m0) s8 (Pq rt σ S m0 s8 (PS8 m0 xs A cur B)) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      At2 k m0 F (Out σ S m0) (Hv m0) bm (Pq rt σ S m0 bm (PBm m0 xs A cur B)) g' st') st :=
  Eventually.bind (s8_step hp hb hS hA) fun _ ⟨_, h⟩ =>
    Eventually.bind (n1_step hp hb hS h) fun _ ⟨_, h⟩ => n2_step hp hb hS h

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs
