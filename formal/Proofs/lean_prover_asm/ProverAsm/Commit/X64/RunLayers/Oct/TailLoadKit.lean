module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailStageKit

/-!
# The radix-8 closure: a group's last lanes, the loads' step

The loads' cuts (`cWh s`, `cL s k`) and their walks: each leaf is refuted for the cut's counts, or calls `memcpy` for
the next half-row into `cL s k'` (`to_cL`), or has the sixteen half-rows and goes to the schedule's first cut `cT 0`,
with the first stage's twiddle zero past it to `cT 2` (`altOk`). `ld_step`: a load's walk, its leaves checked by one
Boolean (`ldLive`).
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Statement.Commit
open ProverX64V3Clmul.Ntt.RunLayersClosure2 LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-- The half-rows' words an edge's ghosts give. -/
def srcσ (σ : List (Nat × Sym)) (m j h t : Nat) : Sym := sv σ (gh 200 m j h t)

/-- The half-rows an edge's ghosts are, as its words. -/
theorem lanes_src [Kraken.Labels] {sh : Shape} {d0 : DataMem} {i c lim : Nat} {σ : List (Nat × Sym)} {E : Env}
    {L : List (Nat × Nat × Nat)} (h : LanesG sh d0 i c lim 200 (gOf σ E) L) :
    LanesAt sh d0 i c lim (srcσ σ) E L := h

/-- **The leaves of a load's walk** handled: the `memcpy` of the next half-row into `cL s k'`, its tests refuting the
counts `Rn`, the regions of the cut `A` inherited; or the schedule's cut `0`, or `2` with the first twiddle zero,
refuting `Re`, the sixteen half-rows as `σE` gives them. -/
def ldLive (s : Bool) (A : Cut2) (k' : Nat) (σN σE : List (Nat × Sym)) (src len : Sym)
    (Rn Re : List Nat) (lf : Leaf) : Bool :=
  (lf.stop == .call "memcpy" (cL s k').i && Dead s Rn lf.conds &&
      callOk2 σN [] [] A (cL s k') A.rs.length lf.S frL bufL [] &&
      (A.dirty ++ frL ++ bufL).all (covered σN (exOf [] []) A (cL s k')) &&
      lf.S.reg .rsp == some (.ptr 4 0) && lf.S.reg .rdi == some (.ptr 4 40) &&
      lf.S.reg .rsi == some src && lf.S.reg .rdx == some len &&
      (List.range 4).all fun t => (List.range 8).all fun u =>
        findWrite 4 (40 + 8 * t + u) lf.S.mem == some (.lit 0, u)) ||
  (Dead s Re lf.conds && [(0, []), (2, [0])].any fun al => altOk s false A (halfL 16) (srcσ σE) [] al lf)

section
variable [Host] {k S : Nat} {a : OctArgs} {m0 : MachineData}
  {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop}

/-- **A load's leaf calls `memcpy` for half-row `k'`** into the buffer, on to `cL s k'`. -/
theorem to_cL (C : OConf tr Rd Wr S a m0) {Sm : Nat} (hmc : McR tr Rd Wr Sm) (hSm : Sm + 1600 ≤ S) (h : OctPre S a m0)
    (hS : 1600 ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {s : Bool} {k' : Nat}
    {g : Nat → BitVec 64} {st st1 : MachineState} (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st)
    {L : List (Nat × Nat)} (hR : A.regions g = R14 a m0 ++ L.map fun p => (g p.1, p.2))
    (hnout : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) →
      ∀ u < n, ¬Out 1384 S m0 (b + BitVec.ofNat 64 u))
    (hd : ∀ x, InLim (A.envAt k g st.data) A.dirty x → InRange a.blk (8 * a.be) x ∨ scratch m0 S x)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "memcpy" (cL s k').i)) {σ : List (Nat × Sym)}
    (hok : callOk2 σ [] [] A (cL s k') A.rs.length Sy frL bufL [] = true)
    (hcov : (A.dirty ++ frL ++ bufL).all (covered σ (exOf [] []) A (cL s k')) = true)
    (hk : ∀ q ∈ σ, 200 ≤ q.1)
    (hB : ∀ d2 : MachineData, OctBase S a m0 d2 → Kept m0.dmem d2.dmem →
      Fresh2 m0 d2 (OutB S a m0) (cL s k') (gOf σ (A.envAt k g st.data)) A.rs.length ∧
      (∀ q ∈ (cL s k').aliases, q.1.eval ((cL s k').envAt k (gOf σ (A.envAt k g st.data)) d2) =
        ((cL s k').envAt k (gOf σ (A.envAt k g st.data)) d2).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ (cL s k').bounds,
        (q.1.eval ((cL s k').envAt k (gOf σ (A.envAt k g st.data)) d2)).toNat < q.2))
    {src len : Sym} (hrsp : Sy.reg .rsp = some (.ptr 4 0)) (hrdi : Sy.reg .rdi = some (.ptr 4 40))
    (hrsi : Sy.reg .rsi = some src) (hrdx : Sy.reg .rdx = some len)
    (hzw : ∀ t < 4, ∀ u < 8, findWrite 4 (40 + 8 * t + u) Sy.mem = some (.lit 0, u))
    {i c : Nat} (ht : TailG S a m0 s g st.data i c) (hrows : a.shape.Rows m0.dmem st.data.dmem i c)
    (hk16 : k' < 16) (hev : k' % 2 = 0 → c < a.n ∧ a.n < c + 4)
    (hodd : k' % 2 = 1 → c + 4 < a.n ∧ ChunkG a g i c ∧ (s = true → SrcG a g i c))
    (hlanes : LanesG a.shape m0.dmem i c a.n 200 (gOf σ (A.envAt k g st.data)) (halfL k'))
    (hsrc : src.eval (A.envAt k g st.data) =
      inRow a.shape a.src (k' / 2) i + BitVec.ofNat 64 (8 * (c + 4 * (k' % 2))))
    (hlen : len.eval (A.envAt k g st.data) = BitVec.ofNat 64 (8 * (a.n - (c + 4 * (k' % 2)))))
    (hpos : c + 4 * (k' % 2) < a.n) (hle : a.n ≤ c + 4 * (k' % 2) + 4) :
    Eventually tr (fun st' => ∃ g', At2 k m0 48 (OutB S a m0) (HB a) (cL s k')
      (PL S a m0 s k') g' st' ∧ g' 57 = g 57) st1 := by
  let E := A.envAt k g st.data
  have hscr := frames_scr (R := R14 a m0) (E := E) h hS rfl rfl hR (lim := frL) (by decide)
  have hk' : ∀ q ∈ σ, 110 ≤ q.1 := fun q hq => Nat.le_trans (by decide) (hk q hq)
  refine (ld_call (shape := OctArgs.shape) (src := OctArgs.src) C hmc (by omega) h hS
    (bo := 40) (by decide) hA ht.base.1 (by rw [hR]; rfl) hnout hd hm hpc
    rfl hok hscr
    (fun d2 x hx => .inl (covered_all (gC_gok _ _ _ _ _) hcov hx)) hB hrsp hrdi hrsi hrdx hzw
    (Q := fun g' d => PL S a m0 s k' g' d ∧ g' 57 = g 57)
    (j := k' / 2) (l := c + 4 * (k' % 2)) (r := a.n - (c + 4 * (k' % 2))) ht.2.1 (by simp; omega) hrows
    (by omega) (by omega) (by omega) (by simp; omega) hsrc hlen fun d2 hb2 hrows2 hbuf => ?_).monoR
    fun _ hs => At2.split' hs
  refine ⟨⟨i, c, ht.keep rfl (fun q hq => .inr (hk q hq)) hb2, hev, fun h1 => ?_, hrows2, hlanes,
    fun t ht4 htn => ?_⟩, show gOf σ E 57 = g 57 from gOf_below (by decide) hk⟩
  · obtain ⟨h2, hch, hsr⟩ := hodd h1
    exact ⟨h2, hch.keep rfl hk', fun hs => (hsr hs).keep rfl hk'⟩
  · rw [hbuf t (by omega)]

/-- What a load's step reaches. -/
def AfterL (k S : Nat) (a : OctArgs) (m0 : MachineData) (s : Bool) (k' : Nat)
    (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  (k' < 16 ∧ ∃ g', At2 k m0 48 (OutB S a m0) (HB a) (cL s k') (PL S a m0 s k') g' st ∧ g' 57 = g 57) ∨
    (∃ q < 11, ∃ g', At2 k m0 48 (OutB S a m0) (HB a) (cT q) (PT q S a m0 s) g' st ∧ g' 57 = g 57)

/-- **A load's walk**: its leaves refuted for the counts `R`, or `ldLive`'s: the `memcpy` of the next half-row (the
counts past `Rn`, `hN`'s facts) or the schedule (the counts past `Re`, `hE`'s). -/
theorem ld_step (C : OConf tr Rd Wr S a m0)
    (hp : Placed code k) {Sm : Nat} (hmc : McR tr Rd Wr Sm) (hSm : Sm + 1600 ≤ S)
    (h : OctPre S a m0) (hS : 1600 ≤ S) {s : Bool} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st) (hin : A.toCut.In Rd Wr g) {cs : List Nat} {lv : List Leaf}
    (hw : run code jt cs A.i A.S = some lv) {R : List Nat} {k' : Nat}
    {σN σE : List (Nat × Sym)} {src len : Sym} {Rn Re : List Nat}
    (hchk : lv.all (fun lf => retB A lf.stop &&
      (Dead s R lf.conds || ldLive s A k' σN σE src len Rn Re lf)) = true) {L : List (Nat × Nat)}
    (hR : A.regions g = R14 a m0 ++ L.map fun p => (g p.1, p.2))
    (hnout : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) →
      ∀ u < n, ¬Out 1384 S m0 (b + BitVec.ofNat 64 u))
    (hd : ∀ x, InLim (A.envAt k g st.data) A.dirty x →
      InLim (A.envAt k g st.data) frD x ∨ InRange a.blk (8 * a.be) x)
    {i c : Nat} (ht : TailG S a m0 s g st.data i c) (hrows : a.shape.Rows m0.dmem st.data.dmem i c)
    (hr : a.n - c ∈ R) (hkN : ∀ q ∈ σN, 200 ≤ q.1)
    (hB : a.n - c ∉ Rn → ∀ d2 : MachineData, OctBase S a m0 d2 → Kept m0.dmem d2.dmem →
      Fresh2 m0 d2 (OutB S a m0) (cL s k') (gOf σN (A.envAt k g st.data)) A.rs.length ∧
      (∀ q ∈ (cL s k').aliases, q.1.eval ((cL s k').envAt k (gOf σN (A.envAt k g st.data)) d2) =
        ((cL s k').envAt k (gOf σN (A.envAt k g st.data)) d2).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ (cL s k').bounds,
        (q.1.eval ((cL s k').envAt k (gOf σN (A.envAt k g st.data)) d2)).toNat < q.2))
    (hN : a.n - c ∉ Rn → k' < 16 ∧ (k' % 2 = 0 → c < a.n ∧ a.n < c + 4) ∧
      (k' % 2 = 1 → c + 4 < a.n ∧ ChunkG a g i c ∧ (s = true → SrcG a g i c)) ∧
      LanesG a.shape m0.dmem i c a.n 200 (gOf σN (A.envAt k g st.data)) (halfL k') ∧
      src.eval (A.envAt k g st.data) =
        inRow a.shape a.src (k' / 2) i + BitVec.ofNat 64 (8 * (c + 4 * (k' % 2))) ∧
      len.eval (A.envAt k g st.data) = BitVec.ofNat 64 (8 * (a.n - (c + 4 * (k' % 2)))) ∧
      c + 4 * (k' % 2) < a.n ∧ a.n ≤ c + 4 * (k' % 2) + 4)
    (hE : a.n - c ∉ Re → c < a.n ∧
      LanesG a.shape m0.dmem i c a.n 200 (gOf σE (A.envAt k g st.data)) (halfL 16)) :
    Eventually tr (AfterL k S a m0 s k' g) st := by
  have hv := ht.reads
  have hnz := nzOf_ok (E := A.envAt k g st.data) (ht.nz h)
  have hc32 := tail_c32 h ht.2.1 ht.2.2.1
  have hd' : ∀ x, InLim (A.envAt k g st.data) A.dirty x → InRange a.blk (8 * a.be) x ∨ scratch m0 S x :=
    fun x hx => (hd x hx).elim (fun hx => .inr (frames_scr (R := R14 a m0) h hS rfl rfl
      (E := A.envAt k g st.data) hR (lim := frD) (by decide) x hx)) .inl
  refine At2.walkT C.lift hp hA hin hw (dead := fun lf => Dead s R lf.conds) hchk
    (fun lf _ hdd => unreached (A := tA s) hdd hr hv hnz hc32) fun lf _ hl st' ⟨hm, hcs, hpc⟩ => ?_
  have hnot : ∀ {R' : List Nat}, Dead s R' lf.conds = true → a.n - c ∉ R' :=
    fun hdd hr' => unreached (A := tA s) hdd hr' hv hnz hc32 hcs
  rcases (Bool.or_eq_true _ _).mp hl with hl | hl
  · simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, and_assoc] at hl
    obtain ⟨hst, hdn, hok, hcov, hrsp, hrdi, hrsi, hrdx, hz⟩ := hl
    rw [hst] at hpc
    obtain ⟨hk16, hev, hodd, hlanes, hsrc, hlen, hpos, hle⟩ := hN (hnot hdn)
    exact (to_cL C hmc hSm h hS hA hR hnout hd' hm hpc hok (List.all_eq_true.mpr hcov) hkN
      (hB (hnot hdn)) hrsp hrdi hrsi hrdx (fun t ht u hu => hz t ht u hu) ht hrows hk16 hev hodd
      hlanes hsrc hlen hpos hle).monoR fun _ h => .inl ⟨hk16, h⟩
  · obtain ⟨hde, hl⟩ := (Bool.and_eq_true _ _).mp hl
    obtain ⟨hcn, hlanes⟩ := hE (hnot hde)
    obtain ⟨al, hal, hok⟩ := List.any_eq_true.mp hl
    have hlt : al.1 < 11 := (show ∀ al ∈ [((0 : Nat), ([] : List Nat)), (2, [0])], al.1 < 11 by decide) al hal
    have hok' : altOk s false A (halfL 16) (srcσ σE) [] al lf = true := hok
    obtain ⟨g', hA', e57⟩ := tl_leaf (big := false) (zA := []) h hS hA ht hcn hrows hR hd (lanes_src hlanes)
      (fun _ h => absurd h List.not_mem_nil) (fun h => absurd h (by decide)) hok' hm hcs hpc
    obtain ⟨g2, hA2, e2⟩ := to_cT hlt ⟨hA'.pc, hA'.fixed, hA'.wf, hA'.m, hA'.kept, hA'.frame, hA'.outer, hA'.born,
      hA'.p.1⟩
    exact .done _ (.inr ⟨al.1, hlt, g2, ⟨hA2.pc, hA2.fixed, hA2.wf, hA2.m, hA2.kept, hA2.frame, hA2.outer, hA2.born,
      i, c, hA2.p⟩, e2.trans e57⟩)

/-! ## The loads' cuts -/

/-- `memcpy`'s length, `8 min(r, 4)` (`111`) or `8 min(r - 4, 4)` (`113`), from the readings. -/
theorem len_eval {s : Bool} {g : Nat → BitVec 64} {d : MachineData} {i c : Nat}
    (ht : TailG S a m0 s g d i c) {E : Env} (hE : E.vars = g) :
    (Sym.var 111).eval E = BitVec.ofNat 64 (8 * min (a.n - c) 4) ∧
      (Sym.var 113).eval E = BitVec.ofNat 64 (8 * min (a.n - c - 4) 4) := by
  have hv := ht.reads
  refine ⟨?_, ?_⟩
  · show E.vars 111 = _
    rw [hE, (hv 111 _ rfl).2]
    simp [Aff.val]
  · show E.vars 113 = _
    rw [hE, (hv 113 _ rfl).2]
    simp [Aff.val]

omit [Host] in
/-- Two half-rows more: row `k / 2`'s, `k` even; row `k / 2`'s second and the next row's first, `k` odd. -/
theorem halfL_two (kk : Nat) : (kk % 2 = 0 → halfL (kk + 2) = halfL kk ++ [(0, kk / 2, 0)] ++ [(0, kk / 2, 1)]) ∧
    (kk % 2 = 1 → halfL (kk + 2) = halfL kk ++ [(0, kk / 2, 1)] ++ [(0, kk / 2 + 1, 0)]) := by
  refine ⟨fun h2 => ?_, fun h2 => ?_⟩
  · rw [show kk + 2 = kk + 1 + 1 from rfl, halfL_succ, halfL_succ, h2, show (kk + 1) / 2 = kk / 2 by omega,
      show (kk + 1) % 2 = 1 by omega]
  · rw [show kk + 2 = kk + 1 + 1 from rfl, halfL_succ, halfL_succ, h2, show (kk + 1) / 2 = kk / 2 + 1 by omega,
      show (kk + 1) % 2 = 0 by omega]

/-- **A load's walk from `cL s k`, `k` even** (`r < 4`): half-row `k` from the buffer, `k + 1` past `n`; then the
`memcpy` of half-row `k + 2` (`k < 14`) or the schedule (`k = 14`). -/
theorem cLe_step (C : OConf tr Rd Wr S a m0)
    (hp : Placed code k) {Sm : Nat} (hmc : McR tr Rd Wr Sm) (hSm : Sm + 1600 ≤ S)
    (h : OctPre S a m0) (hS : 1600 ≤ S) {s : Bool} {kk : Nat} (hk2 : kk % 2 = 0) (hk14 : kk ≤ 14)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (cL s kk) (PL S a m0 s kk) g st) {cs : List Nat}
    {lv : List Leaf} (hw : run code jt cs (cL s kk).i (cL s kk).S = some lv)
    {σ : List (Nat × Sym)} {k' : Nat} {Rn Re : List Nat}
    (hchk : lv.all (fun lf => retB (cL s kk) lf.stop && (Dead s [1, 2, 3] lf.conds ||
      ldLive s (cL s kk) k' σ σ (a8 (rowV s (kk / 2 + 1))) (.var 111) Rn Re lf)) = true)
    (hRn : kk < 14 → Rn = [] ∧ k' = kk + 2) (hRn14 : kk = 14 → Rn = List.range 8)
    (hRe : kk < 14 → Re = List.range 8)
    (hsv : ∀ t < 4, sv σ (gh 200 0 (kk / 2) 0 t) = .load 4 (40 + 8 * t) 8)
    (hkσ : ∀ q ∈ σ, 200 + 4 * kk ≤ q.1) :
    Eventually tr (AfterL k S a m0 s k' g) st := by
  obtain ⟨i, c, ht, hev, -, hrows, hlanes, hbuf⟩ := hA.p
  obtain ⟨hcn, hnc⟩ := hev hk2
  obtain ⟨hb, hG⟩ := ht.base
  have hrs : (cL s kk).rs = rs14 := by simp [cL, hk2]
  obtain ⟨hR, hnout, hR4⟩ := regs14 h hS hrs hA hG
  have hdir : (cL s kk).dirty = frD := by simp [cL, hk2]
  have hro : (cL s kk).ro = roB := by simp [cL, hk2]
  have h76 := ht.2.2.2.2.1.2.2.1
  let E := (cL s kk).envAt k g st.data
  have hσ : ∀ q ∈ σ, 200 ≤ q.1 := fun q hq => by have := hkσ q hq; omega
  -- the half-rows `0 … kk + 1`
  have hl2 : LanesG a.shape m0.dmem i c a.n 200 (gOf σ E) (halfL (kk + 2)) := by
    rw [(halfL_two kk).1 hk2]
    refine lanes_snoc (lanes_snoc (lanes_keepK rfl hlanes hkσ) ?_) (lanes_pad (by simp; omega))
    have := lanes_buf (E := E) (g' := gOf σ E) (k := kk) hR4
      hbuf fun t ht => by
        show (sv σ _).eval E = _
        rw [hk2, hsv t ht]
    rwa [hk2] at this
  refine ld_step C hp hmc hSm h hS hA
    (in14A C h hS hA hrs hG (by rw [hro]; exact roB_lo)) hw
    hchk hR hnout (fun x hx => .inl (hdir ▸ hx)) ht hrows
    (by simp; omega) hσ ?_ ?_ ?_
  · intro hn d2 hb2 _
    rcases Nat.lt_or_ge kk 14 with h14 | h14
    · obtain ⟨rfl, rfl⟩ := hRn h14
      have hl : (cL s kk).rs.length = 14 := by rw [hrs]; rfl
      rw [hl]
      exact b14_facts h hS hA (by simp [cL, hk2]) (by simp [cL, hk2]) rfl
        (fun j hj => gOf_below (by omega) hσ) hG hb2
    · obtain rfl := hRn14 (by omega)
      exact absurd (List.mem_range.mpr (by omega)) hn
  · intro hn
    rcases Nat.lt_or_ge kk 14 with h14 | h14
    · obtain ⟨rfl, rfl⟩ := hRn h14
      have e2 : (kk + 2) % 2 = 0 := by omega
      have e3 : (kk + 2) / 2 = kk / 2 + 1 := by omega
      obtain ⟨h111, -⟩ := len_eval ht (E := E) rfl
      refine ⟨by omega, fun _ => ⟨hcn, hnc⟩, fun h1 => absurd h1 (by omega), hl2, ?_, ?_, by omega, by omega⟩
      · rw [e2, e3, Nat.mul_zero, Nat.add_zero]
        exact a8_eval (c := c) (rowV_eq ht.2.2.2.2.1 (by omega)) h76
      · rw [e2, h111]
        congr 2
        omega
    · obtain rfl := hRn14 (by omega)
      exact absurd (List.mem_range.mpr (by omega)) hn
  · intro hn
    rcases Nat.lt_or_ge kk 14 with h14 | h14
    · exact absurd (List.mem_range.mpr (by omega)) (hRe h14 ▸ hn)
    · obtain rfl : kk = 14 := by omega
      exact ⟨hcn, hl2⟩

/-- **A load's walk from `cL s k`, `k` odd** (`r > 4`): half-row `k` from the buffer; then the next row's first half
loaded whole and the `memcpy` of its second (`k < 15`), or the schedule (`k = 15`). -/
theorem cLo_step (C : OConf tr Rd Wr S a m0)
    (hp : Placed code k) {Sm : Nat} (hmc : McR tr Rd Wr Sm) (hSm : Sm + 1600 ≤ S)
    (h : OctPre S a m0) (hS : 1600 ≤ S) {s : Bool} {kk : Nat} (hk2 : kk % 2 = 1) (hk15 : kk ≤ 15)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (cL s kk) (PL S a m0 s kk) g st) {cs : List Nat}
    {lv : List Leaf} (hw : run code jt cs (cL s kk).i (cL s kk).S = some lv)
    {σ : List (Nat × Sym)} {k' : Nat} {Rn Re : List Nat}
    (hchk : lv.all (fun lf => retB (cL s kk) lf.stop && (Dead s [5, 6, 7] lf.conds ||
      ldLive s (cL s kk) k' σ σ (a84 (rowV s (kk / 2 + 1))) (.var 113) Rn Re lf)) = true)
    (hRn : kk < 15 → Rn = [] ∧ k' = kk + 2) (hRn15 : kk = 15 → Rn = List.range 8)
    (hRe : kk < 15 → Re = List.range 8)
    (hsv : ∀ t < 4, sv σ (gh 200 0 (kk / 2) 1 t) = .load 4 (40 + 8 * t) 8)
    (hsw : kk < 15 → ∀ t < 4, sv σ (gh 200 0 (kk / 2 + 1) 0 t) = .load (ldReg s (kk / 2 + 1)) (8 * t) 8)
    (hkσ : ∀ q ∈ σ, 200 + 4 * kk ≤ q.1) :
    Eventually tr (AfterL k S a m0 s k' g) st := by
  obtain ⟨i, c, ht, -, hodd, hrows, hlanes, hbuf⟩ := hA.p
  obtain ⟨hc4, hch, hsrc⟩ := hodd hk2
  obtain ⟨hb, hG⟩ := ht.base
  have hi := ht.2.1
  have hnc := ht.2.2.2.1
  have hL := ht.2.2.2.2.1
  have h76 := hL.2.2.1
  have hrs : (cL s kk).rs = rs14 ++ ldX s := by simp [cL, hk2]
  have hro : (cL s kk).ro = ldRo s := by simp [cL, hk2]
  obtain ⟨hR, hnout, hd, hR4, -⟩ := regsX (k := k) (st := st) h hS hrs (by simp [cL, hk2]) hA hG
    hi (by omega) hch hsrc
  have hld := regsX_ld (k := k) (d := st.data) hrs hL hch hsrc
  let E := (cL s kk).envAt k g st.data
  have hσ : ∀ q ∈ σ, 200 ≤ q.1 := fun q hq => by have := hkσ q hq; omega
  have hσ' : ∀ q ∈ σ, 110 ≤ q.1 := fun q hq => by have := hkσ q hq; omega
  have hlow : ∀ j < 200, gOf σ E j = g j := fun j hj => gOf_below hj hσ
  have hsame : ∀ p len, a.src = some (p, len) → ∀ x < 8 * a.be,
      E.mem0.get? (a.shape.srcBlk p + BitVec.ofNat 64 x) =
        m0.dmem.get? (a.shape.srcBlk p + BitVec.ofNat 64 x) := fun p len hs =>
    src_same h hS hA (fun x hx => (hd x hx).elim (fun hx => .inr (frames_scr (R := R14 a m0) h hS rfl rfl
      (E := E) hR (lim := frD) (by decide) x hx)) .inl) hs
  have hb1 : ∀ t < 4, c + 4 * 1 + t < a.n →
      kg (gOf σ E) (gh 200 0 (kk / 2) 1 t) = a.shape.val m0.dmem i (c + 4 * 1 + t) 0 (kk / 2) := by
    have := lanes_buf (E := E) (g' := gOf σ E) (k := kk) hR4
      hbuf fun t ht => by
        show (sv σ _).eval E = _
        rw [hk2, hsv t ht]
    rwa [hk2] at this
  refine ld_step C hp hmc hSm h hS hA
    (in_ld C h hS hR hro hi (by omega) hch hsrc) hw hchk hR hnout hd ht hrows
    (by simp; omega) hσ ?_ ?_ ?_
  · intro hn d2 hb2 hk
    rcases Nat.lt_or_ge kk 15 with h15 | h15
    · obtain ⟨rfl, rfl⟩ := hRn h15
      have hrs' : (cL s (kk + 2)).rs = rs14 ++ ldX s := by simp [cL, hk2]
      exact ⟨fresh2_none (Nat.le_of_eq (by rw [hrs, hrs'])),
        bld_facts h hS hA hrs' (by simp [cL, hk2]) rfl
          (fun j hj => hlow j (by omega)) hG hb2 (hL.of_low fun j hj => hlow j (by omega)) id (hch.keep rfl hσ')
          (fun hs => (hsrc hs).keep rfl hσ')⟩
    · obtain rfl := hRn15 (by omega)
      exact absurd (List.mem_range.mpr (by omega)) hn
  · intro hn
    rcases Nat.lt_or_ge kk 15 with h15 | h15
    · obtain ⟨rfl, rfl⟩ := hRn h15
      have e2 : (kk + 2) % 2 = 1 := by omega
      have e3 : (kk + 2) / 2 = kk / 2 + 1 := by omega
      obtain ⟨-, h113⟩ := len_eval ht (E := E) rfl
      refine ⟨by omega, fun h0 => absurd h0 (by omega), fun _ => ⟨hc4, hch, hsrc⟩, ?_, ?_, ?_, by omega,
        by omega⟩
      · rw [(halfL_two kk).2 hk2]
        exact lanes_snoc (lanes_snoc (lanes_keepK rfl hlanes hkσ) hb1)
          (lanes_whole h (E := E) (j := kk / 2 + 1) hi (by simp; omega) hrows hsame (hld _ (by omega))
            fun t ht => show (sv σ _).eval E = _ by rw [hsw h15 t ht])
      · rw [e2, e3, Nat.mul_one]
        exact a84_eval (c := c) (rowV_eq hL (by omega)) h76
      · rw [e2, h113]
        congr 2
        omega
    · obtain rfl := hRn15 (by omega)
      exact absurd (List.mem_range.mpr (by omega)) hn
  · intro hn
    rcases Nat.lt_or_ge kk 15 with h15 | h15
    · exact absurd (List.mem_range.mpr (by omega)) (hRe h15 ▸ hn)
    · obtain rfl : kk = 15 := by omega
      exact ⟨by omega, by rw [halfL_succ 15]; exact lanes_snoc (lanes_keepK rfl hlanes hkσ) hb1⟩

/-- **The first whole load's walk** (`cWh`, `r ≥ 4`): with `r = 4` the schedule, the first halves loaded whole and the
second past `n`; with `r > 4` row `0`'s first half loaded whole and the `memcpy` of its second. -/
theorem cWh_step (C : OConf tr Rd Wr S a m0)
    (hp : Placed code k) {Sm : Nat} (hmc : McR tr Rd Wr Sm) (hSm : Sm + 1600 ≤ S)
    (h : OctPre S a m0) (hS : 1600 ≤ S) {s : Bool} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (cWh s) (PWh S a m0 s) g st) {cs : List Nat}
    {lv : List Leaf} (hw : run code jt cs (cWh s).i (cWh s).S = some lv)
    {σN σE : List (Nat × Sym)}
    (hchk : lv.all (fun lf => retB (cWh s) lf.stop && (Dead s [4, 5, 6, 7] lf.conds ||
      ldLive s (cWh s) 1 σN σE (a84 (rowV s 0)) (.var 113) [0, 1, 2, 3, 4] [0, 1, 2, 3, 5, 6, 7] lf)) =
        true)
    (hsN : ∀ t < 4, sv σN (gh 200 0 0 0 t) = .load (ldReg s 0) (8 * t) 8)
    (hsE : ∀ j < 8, ∀ t < 4, sv σE (gh 200 0 j 0 t) = .load (ldReg s j) (8 * t) 8)
    (hkN : ∀ q ∈ σN, 200 ≤ q.1) :
    Eventually tr (AfterL k S a m0 s 1 g) st := by
  obtain ⟨i, c, ht, hc4, hch, hsrc, hrows⟩ := hA.p
  obtain ⟨hb, hG⟩ := ht.base
  have hi := ht.2.1
  have hnc := ht.2.2.2.1
  have hL := ht.2.2.2.2.1
  have h76 := hL.2.2.1
  have hrs : (cWh s).rs = rs14 ++ ldX s := rfl
  obtain ⟨hR, hnout, hd, hR4, -⟩ := regsX (k := k) (st := st) h hS hrs rfl hA hG hi hc4 hch hsrc
  have hld := regsX_ld (k := k) (d := st.data) hrs hL hch hsrc
  let E := (cWh s).envAt k g st.data
  have hkN' : ∀ q ∈ σN, 110 ≤ q.1 := fun q hq => Nat.le_trans (by decide) (hkN q hq)
  have hsame : ∀ p len, a.src = some (p, len) → ∀ x < 8 * a.be,
      E.mem0.get? (a.shape.srcBlk p + BitVec.ofNat 64 x) =
        m0.dmem.get? (a.shape.srcBlk p + BitVec.ofNat 64 x) := fun p len hs =>
    src_same h hS hA (fun x hx => (hd x hx).elim (fun hx => .inr (frames_scr (R := R14 a m0) h hS rfl rfl
      (E := E) hR (lim := frD) (by decide) x hx)) .inl) hs
  refine ld_step C hp hmc hSm h hS hA (in_ld C h hS hR rfl hi hc4 hch hsrc) hw hchk hR hnout hd ht hrows
    (by simp; omega) hkN ?_ ?_ ?_
  · intro hn d2 hb2 hk
    have hlow : ∀ j < 200, gOf σN E j = g j := fun j hj => gOf_below hj hkN
    exact ⟨fresh2_none (by cases s <;> decide), bld_facts (s := s) h hS hA rfl rfl rfl
      (fun j hj => hlow j (by omega)) hG hb2 (hL.of_low fun j hj => hlow j (by omega)) id (hch.keep rfl hkN')
      (fun hs => (hsrc hs).keep rfl hkN')⟩
  · intro hn
    obtain ⟨-, h113⟩ := len_eval ht (E := E) rfl
    refine ⟨by decide, fun h0 => absurd h0 (by decide), fun _ => ⟨by simp at hn; omega, hch, hsrc⟩, ?_, ?_, ?_,
      by simp at hn; omega, by omega⟩
    · rw [show halfL 1 = [] ++ [(0, 0, 0)] from rfl]
      exact lanes_snoc (fun e he => absurd he (List.not_mem_nil))
        (lanes_whole h (E := E) hi (by simp) hrows hsame (hld 0 (by decide)) fun t ht =>
          show (sv σN _).eval E = _ by rw [hsN t ht])
    · exact a84_eval (c := c) (rowV_eq hL (j := 0) (by decide)) h76
    · rw [h113]
      congr 2
      omega
  · intro hn
    have h4 : a.n = c + 4 := by simp at hn; omega
    refine ⟨by omega, fun e he t ht4 hl => ?_⟩
    simp only [halfL, List.mem_map, List.mem_range] at he
    obtain ⟨m, hm, rfl⟩ := he
    rcases Nat.mod_two_eq_zero_or_one m with hm2 | hm2
    · have := lanes_whole h (g' := gOf σE E) (E := E) (j := m / 2) hi (by simp; omega) hrows hsame
        (hld _ (by omega)) (fun t ht => show (sv σE _).eval E = _ by rw [hsE _ (by omega) t ht]) t ht4
      simp only [hm2] at hl ⊢
      exact this (by simp; omega)
    · simp only [hm2] at hl
      omega

end

end

end ProverAsm.Commit.X64.RunLayers.Oct
