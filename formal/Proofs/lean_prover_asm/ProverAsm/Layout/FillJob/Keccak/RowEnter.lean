module

public import ProverAsm.Layout.FillJob.Keccak.RowAddr
public import ProverAsm.Layout.FillJob.Keccak.StepsKeccakF
public import ProverAsm.Layout.FillJob.Block.Rows
public import ProverAsm.Layout.FillJob.Block.SiteNext

/-!
# `KECCAK`'s rows: into the rows' head

`RowH`: what the head `cW` holds at row `j`, its regions 21 to 23 row `j`'s addresses (`RowA`). `row_enter`: a leaf at
the head has them, from the values the edge gives their base ghosts. `step_cR_cW`, `step_cKr_cW`: the first row, every
state permuted.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Layout.FillJob.Block
open ProverAsm.Model.Witness.Tables (runRows)
open ProverAsm.Contract.Layout.FillJobKeccak (code frameSize bufOff)

@[expose] public section

/-- **What the rows' head holds** at row `j`. -/
structure RowH [Kraken.Labels] (J : Job) (j : Nat) (g : Nat → BitVec 64) (m : MachineData) : Prop
    extends RowB J j g m where
  adr : RowA J j (g 24) (g 25) (g 26)

end

public section

theorem mask14 {n : Nat} (hn : n < 2 ^ 64) :
    BinOp.apply .and .W32 (BitVec.ofNat 64 n) (BitVec.ofNat 64 16383) = BitVec.ofNat 64 (n % 2 ^ 14) := by
  have h : BinOp.apply .and .W32 (BitVec.ofNat 64 n) (BitVec.ofNat 64 16383) =
      BitVec.ofNat 64 n &&& BitVec.ofNat 64 16383 := by
    simp only [BinOp.apply, low, ext]
    bv_decide
  rw [h]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    show 16383 % 2 ^ 64 = 2 ^ 14 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt n (by decide)) (by decide))]

section
variable [Host] {k : Nat} {J : Job}

/-- The block's first row (`664(%rsp)`, ghost 1083). -/
theorem Start.v1083 (hJ : Start J) : startG J.y J.m0 1083 = BitVec.ofNat 64 J.st := by
  have hpre := hJ.pre
  rw [startG_word J.y J.m0 (by decide), show 8 * (1083 - 1000) = 664 from rfl,
    hpre.1.2.2.2.2.2.2.2.2.2.2.2.1.2, Job.st, Nat.mul_comm J.t]

omit [Host] in
/-- The chunk header's address, evaluated. -/
theorem enCh_eval [Kraken.Labels] {E : Env} {b x : Sym} {cp : BitVec 64} {st j : Nat} (hb : b.eval E = cp)
    (hx : x.eval E = BitVec.ofNat 64 j) (h : E.vars 1083 = BitVec.ofNat 64 st) (hlt : st + j < 2 ^ 64) :
    (enCh b x).eval E = cp + BitVec.ofNat 64 (24 * ((st + j) / 2 ^ 14)) := by
  have e : BitVec.ofNat 64 j + BitVec.ofNat 64 st = BitVec.ofNat 64 (st + j) := by
    rw [← BitVec.ofNat_add, Nat.add_comm]
  simp only [enCh, Sym.eval, hb, hx, h, mul64, shr14]
  simp only [BinOp.apply, low_W64, ext_W64, e]
  rw [chunk_off, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

omit [Host] in
/-- The row's address, evaluated. -/
theorem enRw_eval [Kraken.Labels] {E : Env} {b x : Sym} {p : BitVec 64} {st j : Nat} (hb : b.eval E = p)
    (hx : x.eval E = BitVec.ofNat 64 j) (h : E.vars 1083 = BitVec.ofNat 64 st) (hlt : st + j < 2 ^ 64) :
    (enRw b x).eval E = p + BitVec.ofNat 64 (176 * ((st + j) % 2 ^ 14)) := by
  have e : BinOp.apply .add .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 st) = BitVec.ofNat 64 (st + j) := by
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add, Nat.add_comm]
  simp only [enRw, Sym.eval, hb, hx, h, e, mask14 hlt, mul64]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

/-- A word at `8` past an address the claims read, loaded by its offset from the frame. -/
theorem enLd_eval (hJ : Start J) {A : Cut2} (hcA : KCut A) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k J.m0 8 J.Out H0 A P g st) {a : Sym} {v w : BitVec 64}
    (ha : a.eval (A.envAt k g st.data) = v) (hu : UsizeAt J.m0.dmem (v + BitVec.ofNat 64 8) w.toNat)
    (hr : ∀ i < 8, Fr J (v + BitVec.ofNat 64 (8 + i))) : (enLd a).eval (A.envAt k g st.data) = w := by
  have hb : (A.envAt k g st.data).base 0 = g 17 := by
    rw [Env.base_eq (Fragment.region0 hA (size := frameSize) hcA.r0 st.data)]
    exact (Fragment.base17 hA).symm
  show (A.envAt k g st.data).load 0 (8 + (BinOp.apply .sub .W64 (a.eval _) (g 17)).toNat) 8 = w
  rw [ha, ProverAsm.Commit.X64.LeafHash.load_of_wordAt (by decide) (v := w.toNat) ?_, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]
  have e : g 17 + BitVec.ofNat 64 (8 + (BinOp.apply .sub .W64 v (g 17)).toNat) = v + BitVec.ofNat 64 8 := by
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm (BitVec.ofNat 64 8),
      ← BitVec.add_assoc, BitVec.add_comm (g 17), BitVec.sub_add_cancel]
  rw [hb, e]
  exact wordAt_agree (ProverAsm.Bus.X64.wordAt_of_usizeAt hu) fun u hu' => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact reads_same hJ.pre hJ.s8 hcA hA (hr u hu')

/-- **The head's aliases and bounds** at a cut whose regions 21 to 23 are row `j`'s addresses. -/
theorem head_als (hJ : Start J) {B : Cut2} (h0 : B.rs[0]? = some (17, frameSize + 8)) (h21 : B.rs[21]? = some (24, 32))
    (h22 : B.rs[22]? = some (25, 24)) (h23 : B.rs[23]? = some (26, 172)) {j : Nat} {g' : Nat → BitVec 64}
    {d : MachineData} (hB : RowB J j g' d) (hR' : RowA J j (g' 24) (g' 25) (g' 26))
    (h17 : g' 17 = Fragment.fragBase J.m0) :
    (∀ q ∈ hdAls, q.1.eval (B.envAt k g' d) = (B.envAt k g' d).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
      ∀ q ∈ (Sym.var 50, 32) :: alignAll, (q.1.eval (B.envAt k g' d)).toNat < q.2 := by
  have hpre := hJ.pre
  have hlt : J.st + j < 2 ^ 64 := by
    have h1 := hB.hj
    have h2 := hJ.nR_lt
    have h3 := hB.hst
    unfold Job.n at h1
    omega
  have h24 := hR'.ra_eq
  obtain ⟨cp, hcp, hch⟩ := hR'.ch_eq
  obtain ⟨q, hq, hrw⟩ := hR'.rw_eq
  set E' := B.envAt k g' d with hE'
  have b21 : E'.base 21 = g' 24 := base_of h21 g' d
  have b22 : E'.base 22 = g' 25 := base_of h22 g' d
  have b23 : E'.base 23 = g' 26 := base_of h23 g' d
  have b0 : E'.base 0 = Fragment.fragBase J.m0 := (base_of h0 g' d).trans h17
  have hsm : ∀ {a}, Fr J a → d.dmem.get? a = J.m0.dmem.get? a := fun h =>
    BlockMem.reads hpre hJ.s8 hB.com.1.1 (.inl h)
  have ld : ∀ {r a w}, E'.base r = a → UsizeAt J.m0.dmem (a + BitVec.ofNat 64 8) w →
      (∀ i < 24, Fr J (a + BitVec.ofNat 64 i)) → E'.load r 8 8 = BitVec.ofNat 64 w := fun {r a w} hb hu hf =>
    ProverAsm.Commit.X64.LeafHash.load_of_wordAt (by decide) (by
      rw [hb]
      exact wordAt_agree (ProverAsm.Bus.X64.wordAt_of_usizeAt hu) fun u hu' => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hsm (hf _ (by omega)))
  have l21 : (Sym.load 21 8 8).eval E' = cp := by
    refine (ld b21 hcp fun i hi => (hR'.rd.1 i (by omega)).1).trans ?_
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have l22 : (Sym.load 22 8 8).eval E' = q := by
    refine (ld b22 hq fun i hi => (hR'.rd.2.1 i hi).1).trans ?_
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have v42 : E'.vars 42 = startG J.y J.m0 42 := hB.com.2.2 42 (by decide)
  have v1083 : E'.vars 1083 = BitVec.ofNat 64 J.st := (hB.com.2.2 1083 (by decide)).trans hJ.v1083
  have v50 : (Sym.var 50).eval E' = BitVec.ofNat 64 j := hB.row
  have a22 : keyChunk.eval E' = g' 25 := (enCh_eval l21 v50 v1083 hlt).trans hch.symm
  have a23 : keyRow.eval E' = g' 26 := (enRw_eval l22 v50 v1083 hlt).trans hrw.symm
  have a23' : keyRow'.eval E' = g' 26 := by
    refine Eq.trans ?_ a23
    show BinOp.apply .add .W64 _ _ = BinOp.apply .add .W64 _ _
    simp only [BinOp.apply, low_W64, ext_W64]
    exact BitVec.add_comm _ _
  have h8 : 8 ≤ (rspOf J.m0).toNat := by have := hpre.2.2.2.2.1.1; have := hJ.s8; omega
  refine ⟨fun q' hq' => ?_, fun q' hq' => ?_⟩
  · have z : ∀ b : BitVec 64, b + BitVec.ofInt 64 0 = b := fun b => BitVec.add_zero b
    simp only [hdAls, List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl
    · show keyRows.eval E' = E'.base 21 + _
      rw [z, b21, h24, ← v42]
      rfl
    · show E'.vars 42 = E'.base 21 + BitVec.ofInt 64 (-160)
      rw [b21, h24, v42, BitVec.add_assoc]
      exact (BitVec.add_zero _).symm
    · show keyChunk.eval E' = E'.base 22 + _
      rw [z, b22, a22]
    · show keyRow.eval E' = E'.base 23 + _
      rw [z, b23, a23]
    · show keyRow'.eval E' = E'.base 23 + _
      rw [z, b23, a23']
  · rcases List.mem_cons.mp (hq') with rfl | hq''
    · show ((Sym.var 50).eval E').toNat < 32
      have hj := hB.hj
      have hr : runRows = 32 := rfl
      unfold Job.n at hj
      rw [v50, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    · exact align_ok hpre.1.1 h8 hpre.2.2.2.2.2.2.2.2.1 b0 q' hq''

omit [Host] in
/-- The rows' head has `KECCAK`'s shape. -/
theorem kcW : KCut cW := by decide +kernel

/-- **A leaf at the rows' head**, row `j` of the block: its regions 21 to 23 are the row's addresses. -/
theorem row_enter (hJ : Start J) {A : Cut2} (hcA : KCut A) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : At2 k J.m0 8 J.Out H0 A P g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + cW.i)) {σ : List (Nat × Sym)}
    {p : Nat} (hp : 21 ≤ p) (hok : edgeOk2 σ A cW p S dirtyAll = true) {j : Nat}
    (hB : RowB J j (gOf σ (A.envAt k g st.data)) st'.data) (h17 : gOf σ (A.envAt k g st.data) 17 = g 17)
    (h1083 : g 1083 = startG J.y J.m0 1083)
    (h24 : gOf σ (A.envAt k g st.data) 24 = startG J.y J.m0 42 + BitVec.ofNat 64 160) {cb x : Sym}
    (hσ : svIs σ (enG cb x) = true)
    (hcb : ∀ cp : BitVec 64, UsizeAt J.m0.dmem (startG J.y J.m0 42 + BitVec.ofNat 64 160 + BitVec.ofNat 64 8) cp.toNat →
      (∀ i < 8, Fr J (startG J.y J.m0 42 + BitVec.ofNat 64 160 + BitVec.ofNat 64 (8 + i))) →
      cb.eval (A.envAt k g st.data) = cp) :
    At2 k J.m0 8 J.Out H0 cW (RowH J j) (gOf σ (A.envAt k g st.data)) st' := by
  obtain ⟨ra, ch, rw', hR⟩ := row_addr hJ hB.hj
  obtain rfl := hR.ra_eq
  have hpre := hJ.pre
  have hcW : KCut cW := kcW
  set E := A.envAt k g st.data with hE
  set g' := gOf σ E with hg'
  have hx : x.eval E = BitVec.ofNat 64 j := by
    rw [← gOf_svIs (env := E) hσ (x := 50) (e := x) (by simp [enG])]
    exact hB.row
  have hst : E.vars 1083 = BitVec.ofNat 64 J.st := h1083.trans hJ.v1083
  have hlt : J.st + j < 2 ^ 64 := by
    have h1 := hB.hj
    have h2 := hJ.nR_lt
    have h3 := hB.hst
    unfold Job.n at h1
    omega
  obtain ⟨cp, hcp, hch⟩ := hR.ch_eq
  obtain ⟨q, hq, hrw⟩ := hR.rw_eq
  have hcbv := hcb cp hcp fun i hi => (hR.rd.1 _ (by omega)).1
  have e25 : (enCh cb x).eval E = ch := (enCh_eval hcbv hx hst hlt).trans hch.symm
  have h25 : g' 25 = ch := (gOf_svIs (env := E) hσ (by simp [enG])).trans e25
  have h26 : g' 26 = rw' := by
    refine (gOf_svIs (env := E) hσ (x := 26) (e := enRw (enLd (enCh cb x)) x) (by simp [enG])).trans ?_
    exact (enRw_eval (enLd_eval hJ hcA hA e25 hq fun i hi => (hR.rd.2.1 _ (by omega)).1) hx hst hlt).trans hrw.symm
  have hR' : RowA J j (g' 24) (g' 25) (g' 26) := by rw [h24, h25, h26]; exact hR
  have hkept : Kept J.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hreg : ∀ r, p ≤ r → ∀ b n, (cW.regions g')[r]? = some (b, n) → 0 < n ∧ NoWrap b n ∧ Mapped st'.data.dmem b n ∧
      ∀ i < n, Fr J (b + BitVec.ofNat 64 i) ∨ InRegions J.tb (b + BitVec.ofNat 64 i) := by
    intro r hr b n hb
    rw [Cut.regions_get] at hb
    have hl : r < 24 := by
      by_contra hc
      rw [List.getElem?_eq_none (show cW.rs.length ≤ r from Nat.le_of_not_lt hc)] at hb
      cases hb
    have hr3 : r = 21 ∨ r = 22 ∨ r = 23 := by omega
    rcases hr3 with rfl | rfl | rfl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      exact ⟨by decide, hR'.nw.1, fun i hi => hkept _ (hR'.rd.1 i hi).2, fun i hi => .inl (hR'.rd.1 i hi).1⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      exact ⟨by decide, hR'.nw.2.1, fun i hi => hkept _ (hR'.rd.2.1 i hi).2, fun i hi => .inl (hR'.rd.2.1 i hi).1⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      exact ⟨by decide, hR'.nw.2.2, fun i hi => hkept _ (hR'.rd.2.2 i hi).2, fun i hi => .inl (hR'.rd.2.2 i hi).1⟩
  have hab := head_als (k := k) (B := cW) hJ rfl rfl rfl rfl hB hR' (h17.trans (Fragment.base17 hA))
  refine hA.next hm hpc hok (fresh_bytesN hpre hJ.s8 hcW (by omega) (h17.trans (Fragment.base17 hA)) hreg)
    hab.1 hab.2 (fun a h => .inl ?_) { hB with adr := hR' }
  rcases inLim_append.mp (h.resolve_right id) with h | h
  · rw [isCut_dirty hcA] at h
    exact inLim_keep (A := A) (B := cW) hcA.r0 rfl h17 h
  · exact inLim_keep (A := A) (B := cW) hcA.r0 rfl h17 h

/-- **The first row's head**, from a leaf that writes nothing, every state permuted. -/
theorem enter_first (hJ : Start J) {A : Cut2} (hcA : KCut A) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : At2 k J.m0 8 J.Out H0 A P g st) (hO : OAt J J.n g st.data)
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + cW.i))
    (hok : edgeOk2 (kσ A cW S) A cW (pOf edgeCap A cW) S dirtyAll = true) (hp : 21 ≤ pOf edgeCap A cW)
    (h0 : S.mem = []) (hk : svKeep (kσ A cW S) postKeep = true)
    (hσ : svIs (kσ A cW S) ((24, enRa) :: enG (enLd enRa) (.lit 0)) = true) :
    At2 k J.m0 8 J.Out H0 cW (RowH J 0) (gOf (kσ A cW S) (A.envAt k g st.data)) st' := by
  obtain ⟨⟨hC, hlt, hW, hbuf⟩, hL, hOs, hpn⟩ := hO
  have ek : ∀ x ∈ postKeep, gOf (kσ A cW S) (A.envAt k g st.data) x = g x := fun x hx => gOf_svKeep hk hx
  have hsame : ∀ a, st'.data.dmem.get? a = st.data.dmem.get? a :=
    fun a => hm.sameOutside_within hA.wf (writesWithin_nil h0 []) a fun ⟨_, hq, _⟩ => List.not_mem_nil hq
  have h42 : g 42 = startG J.y J.m0 42 := hC.2.2 42 (by decide)
  have era : enRa.eval (A.envAt k g st.data) = startG J.y J.m0 42 + BitVec.ofNat 64 160 := by
    simp only [enRa, Sym.eval, BinOp.apply, low_W64, ext_W64]
    exact congrArg (· + BitVec.ofNat 64 160) h42
  have h50 := gOf_svIs (env := A.envAt k g st.data) hσ (x := 50) (e := .lit 0) (by simp [enG])
  obtain ⟨⟨hC', hlt', hW', hbuf'⟩, hL', hO', -⟩ := OAt.keep ⟨⟨hC, hlt, hW, hbuf⟩, hL, hOs, hpn⟩
    (common_leaf hJ hcA hA hC hm (b := true) (frameOk_nil h0) fun x hx => ek x (keepG_postKeep hx))
    (hW.keep fun x hx => ek x (mem_postKeep hx)) fun o _ _ => hsame _
  refine row_enter hJ hcA hA hm hpc hp hok ⟨hC', hlt', hW', hL', hO', hbuf', (Job.n_bounds hJ hlt).1, h50⟩
    (ek 17 (by decide)) (hC.2.2 1083 (by decide)) ((gOf_svIs hσ (List.mem_cons_self ..)).trans era)
    (cb := enLd enRa) (x := .lit 0) ?_ fun cp hcp hf => enLd_eval hJ hcA hA era hcp hf
  simp only [svIs, List.all_cons, Bool.and_eq_true] at hσ ⊢
  exact hσ.2

/-- **`cR`'s step to the rows' head** (no state left). -/
theorem step_cR_cW (hJ : Start J) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k J.m0 8 J.Out H0 cR (fun g m => OAt J (4 * (J.n / 4)) g m ∧ R14At J g) g st) {st' : MachineState}
    (hm : Match (cR.envAt k g st.data) wR.S0 st'.data) (hpc : st'.pc = Host.addrOf (k + cW.i)) (hn4 : J.n % 4 = 0) :
    At2 k J.m0 8 J.Out H0 cW (RowH J 0) (gOf (kσ cR cW wR.S0) (cR.envAt k g st.data)) st' := by
  have hO := hA.p.1
  rw [show 4 * (J.n / 4) = J.n by omega] at hO
  exact enter_first hJ (by kc) hA hO hm hpc edge_cR_cW_0 (by decide +kernel) leaf_cR.1 leaf_cR.2.1 enter_cR

/-- **`cKr`'s step to the rows' head** (the last state permuted). -/
theorem step_cKr_cW (hJ : Start J) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k J.m0 8 J.Out H0 cKr (KAt J true) g st) (hO : OAt J J.n g st.data) {st' : MachineState}
    (hm : Match (cKr.envAt k g st.data) wKr.S1 st'.data) (hpc : st'.pc = Host.addrOf (k + cW.i)) :
    At2 k J.m0 8 J.Out H0 cW (RowH J 0) (gOf (kσ cKr cW wKr.S1) (cKr.envAt k g st.data)) st' :=
  enter_first hJ (by kc) hA hO hm hpc edge_cKr_cW_1 (by decide +kernel) leaf_cKr.2.2.2.1 leaf_cKr.2.2.2.2.1 enter_cKr

end

end

end ProverAsm.Layout.FillJob.Keccak
