module

public import ProverX64V3Clmul.Whir.FillStrips.Enter

/-!
# The sparse transform's first pass: what holds between its parts

- `Kd`: the strips of the windows that a claim has done. `Win`: what the ghosts say of a window. `At0`: a cut of a claim's segment where no window's vector is held.
- `EdTo`, `edTo`: an edge to a cut without own regions. `inl1`: what an edge writes in a cut's first own region.
-/

namespace ProverX64V3Clmul.Whir.FillStrips

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.FnWalk
open ProverX64V3Clmul.Whir.ChunkWalk (noH toNat_ofNat_of toNat_off ev_eq and64)
open ProverX64V3Clmul.Whir.RunReplica (noOwn sCut)

@[expose] public section

/-- **The strips of the windows below `w`** of the claim are in `stage`. -/
def Kd (A : FillAt) (D : FillData) (c : Claim) (w : Nat) (d : DataMem) : Prop :=
  ∀ u < 2 ^ D.dim, c.start ≤ D.winOf u → D.winOf u < w → D.occ.getD (D.winOf u) false = true →
    ∀ o < 24, d.get? (A.stage + BitVec.ofNat 64 (24 * u + o)) = some ((D.new u).toBytes.getD o 0)

/-- **What the ghosts say of window `w`**, with `data` in the block `b1`. -/
structure Win (c : Claim) (b1 : BitVec 64 × Nat) (w : Nat) (g : Nat → BitVec 64) : Prop extends Arg c g where
  g50 : g 50 = b1.1
  g53 : g 53 = BitVec.ofNat 64 w

end

public section

variable {A : FillAt} {D : FillData} {c : Claim} {m : MachineData} {S : Nat} {b : Bool} {bs : List (BitVec 64 × Nat)} {d : DataMem} {b1 : BitVec 64 × Nat} {w : Nat}
  {g g' : Nat → BitVec 64}

theorem Win.of (h : Win c b1 w g) (e : ∀ i < 54, g' i = g i) : Win c b1 w g' :=
  ⟨h.toArg.of fun i hi ↦ e i (by omega), (e 50 (by decide)).trans h.g50, (e 53 (by decide)).trans h.g53⟩

/-- An element of `stage` that a claim writes. -/
theorem stageB [Kraken.Labels] (f : D.Fit) (p : FillPlace A D) {u o : Nat} (hu : u < 2 ^ D.dim) (ho : o < 24) (h1 : c.start ≤ D.winOf u) (h2 : D.winOf u < c.stop)
    (h3 : D.occ.getD (D.winOf u) false = true) : fillW A D c (A.stage + BitVec.ofNat 64 (24 * u + o)) := by
  have _ := f.dim
  have hN := p.stage
  have e : (A.stage + BitVec.ofNat 64 (24 * u + o) - A.stage).toNat = 24 * u + o := by
    rw [show A.stage + BitVec.ofNat 64 (24 * u + o) - A.stage = BitVec.ofNat 64 (24 * u + o) by rw [BitVec.add_comm]; exact BitVec.add_sub_cancel _ _, toNat_ofNat_of (by omega)]
  refine ⟨by rw [e]; omega, ?_⟩
  rw [e, show (24 * u + o) / 24 = u by omega]
  exact ⟨⟨h1, h2⟩, h3⟩

theorem Kd.of [Kraken.Labels] (h : Clm A D c m S) {d0 d' : DataMem} (hw : w ≤ c.stop) (hk : Kd A D c w d0) (hs : ∀ q, fillW A D c q → d'.get? q = d0.get? q) : Kd A D c w d' :=
  fun u hu h1 h2 h3 o ho ↦ (hs _ (stageB h.inv.fit h.inv.place hu ho h1 (by omega) h3)).trans (hk u hu h1 h2 h3 o ho)

/-- **The strips are the effect's.** -/
theorem kd_eff [Kraken.Labels] (h : Clm A D c m S) (hk : Kd A D c c.stop d) {q : BitVec 64} (hq : fillW A D c q) : d.get? q = (fillEff A D c m.dmem).get? q := by
  have hN := h.inv.place.stage
  obtain ⟨q1, q2, q3⟩ := hq
  have eq : A.stage + BitVec.ofNat 64 (q - A.stage).toNat = q := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm]; exact BitVec.sub_add_cancel _ _
  unfold fillEff
  rw [get?_writeBytes _ _ _ _ _ (by omega), ite_eq_left q1, eq, ite_eq_left (show fillW A D c q from ⟨q1, q2, q3⟩)]
  have := hk ((q - A.stage).toNat / 24) (by omega) q2.1 q2.2 q3 ((q - A.stage).toNat % 24) (Nat.mod_lt _ (by decide))
  rw [show 24 * ((q - A.stage).toNat / 24) + (q - A.stage).toNat % 24 = (q - A.stage).toNat by omega, eq] at this
  exact this

section
variable [Host] {k : Nat} {st st' : MachineState} {B B' : Cut2} {P P' : (Nat → BitVec 64) → DataMem → Prop} {tr : MachineState → (MachineState → Prop) → Prop} {x : Fx}

/-- A test of a value against zero. -/
theorem zero_eval {env : Env} {s : Sym} : (zeroS s).eval env = decide (s.eval env = 0) := by
  rw [zeroS, ev_eq]
  show decide (BinOp.apply .and .W64 (s.eval env) (s.eval env) = BitVec.ofNat 64 0) = _
  rw [and64, BitVec.and_self]; rfl

omit [Host] in
theorem no_dead [Kraken.Labels] {env : Env} : ∀ q ∈ ([] : List (SBool × Bool)), q.1.eval env = !q.2 := fun _ h ↦ by cases h

/-- **An edge to a cut without own regions**, from a cut without own regions. -/
theorem edTo {p : Nat} (C : Ctx x (L p) (Gj A D) code k tr) (hA : At2 k x.m0 (L p).F (x.Out (L p).F) noH B (PB x (L p).N (Gj A D) P) g st)
    (sB : Shape (L p) [] [] B) (sB' : Shape (L p) [] [] B') {SS : SState} (hm : Match (B.envAt k g st.data) SS st'.data) (hpc : st'.pc = Host.addrOf (k + B'.i))
    {σ : List (Nat × Sym)} {y : SState → Bool} (hok : (edge (L p) σ B B' SS [] && y SS) = true) (ha : B'.aliases = []) (hb : B'.bounds = [])
    (hP : (∀ q, ¬ scratch x.m0 x.S q → ¬ InLim (B.envAt k g st.data) [] q → st'.data.dmem.get? q = st.data.dmem.get? q) →
      P' (gOf σ (B.envAt k g st.data)) st'.data.dmem) : AtC x (L p) (Gj A D) k B' P' st' :=
  C.to hA sB noOwn sB' hm hpc (Bool.and_eq_true _ _ ▸ hok).1 (by simp) (by simp) noOwn (fun _ h ↦ by rw [ha] at h; cases h) (fun _ h ↦ by rw [hb] at h; cases h) hP

omit [Host] in
/-- The limit of a cut's first own region. -/
theorem lim1 {p j n o e : Nat} {own : List (Nat × Nat)} (hs : Shape (L p) [] ((j, n) :: own) B) (he : e ≤ n) : ∀ q ∈ [(22, o, e)], ∀ b n', (B.regions g)[q.1]? = some (b, n') → q.2.2 ≤ n' := by
  intro q hq b n' h
  rw [List.mem_singleton] at hq
  subst hq
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj ((hs.own_get (i := 0) rfl g).symm.trans h))
  exact he

/-- **What an edge writes in a cut's first own region**, a part of the block `b1`. -/
theorem inl1 {p j n o e x : Nat} {own : List (Nat × Nat)} {m' : MachineData} (hs : Shape (L p) [] ((j, n) :: own) B) (hg : g j = b1.1 + BitVec.ofNat 64 x)
    (hN : NoWrap b1.1 b1.2) (hx : x + n ≤ b1.2) (he : e ≤ n) (hn : 0 < n) : ∀ q, InLim (B.envAt k g m') [(22, o, e)] q →
      InRange b1.1 b1.2 q ∧ b1.1.toNat + x + o ≤ q.toNat ∧ q.toNat < b1.1.toNat + x + e := by
  rintro q ⟨r, hr, a, z, hb, h1, h2⟩
  rw [List.mem_singleton] at hr
  subst hr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((hs.own_get (i := 0) rfl g).symm.trans hb))
  have e1 : (g j).toNat = b1.1.toNat + x := by rw [hg, toNat_off hN (by omega)]
  simp only at h1 h2
  rw [e1] at h1 h2
  exact ⟨(inRange_iff hN).2 (by omega), h1, h2⟩

end

end

end ProverX64V3Clmul.Whir.FillStrips
