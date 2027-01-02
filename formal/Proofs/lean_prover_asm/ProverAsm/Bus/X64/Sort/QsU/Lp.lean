module

public import ProverAsm.Bus.X64.Sort.QsU.Piv
public import ProverAsm.Contract.Sort.Pcs

/-!
# `quicksort<usize>`: the loop's head and the step after `median3_rec`

`lp_step`: the limit spent, `heapsort`'s tail call on `cur`; from `64` elements `median3_rec` on the runs of `n / 8`
at the candidates `v[0]`, `v[4 (n / 8)]`, `v[7 (n / 8)]`, back at `m3`; else the median of the candidates the pivot,
into the ancestor test (`an`) or the pivot's swap (`pz`), the limit decremented. `m3_step`: `median3_rec`'s result
the pivot, the same.
-/

namespace ProverAsm.Bus.X64.Sort.QsU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort ProverAsm.Bus.X64.Sort.Qs
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)
open ProverX64V3Clmul.Std.UsizeLt4
open QsL (σOf limOf condsOk_mem)

set_option Elab.async false

@[expose] public section

/-! ## The candidates -/

section
variable [Kraken.Labels] {E : Env}

/-- The second candidate's address, `v[4 (n / 8)]`. -/
theorem ev_vB {v n : Sym} {w : BitVec 64} {N : Nat} (hv : v.eval E = w) (hn : n.eval E = BitVec.ofNat 64 N)
    (hN : N < 2 ^ 60) : (vBOf v n).eval E = w + BitVec.ofNat 64 (8 * (4 * (N / 8))) := by
  have hq : (q8Of n).eval E = BitVec.ofNat 64 (N / 8) := QsL.ev_q8 hn (by omega)
  rw [vBOf, add64, ev_add, hv, QsP.ev_shl5 hq (by omega)]
  congr 2
  omega

/-- The third candidate's address, `v[7 (n / 8)]`. -/
theorem ev_vC {v n : Sym} {w : BitVec 64} {N : Nat} (hv : v.eval E = w) (hn : n.eval E = BitVec.ofNat 64 N)
    (hN : N < 2 ^ 60) : (vCOf v n).eval E = w + BitVec.ofNat 64 (8 * (7 * (N / 8))) := by
  have hq : (q8Of n).eval E = BitVec.ofNat 64 (N / 8) := QsL.ev_q8 hn (by omega)
  rw [vCOf, add64, ev_add, hv]
  show w + BinOp.apply .mul .W64 ((q8Of n).eval E) (BitVec.ofNat 64 56) = _
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [hq, ← BitVec.ofNat_mul]
  congr 2
  omega

end

/-- The loop's head's regions: the GOT slot, the candidates. -/
def lpK (pl n : Nat) : List RK := [.got, .el pl 1, .el (pl + 4 * (n / 8)) 1, .el (pl + 7 * (n / 8)) 1]

theorem lpK_dis {pl n : Nat} (h : 33 ≤ n) : (lpK pl n).Pairwise RK.Dis := by
  simp [lpK, RK.Dis]; omega

section
variable [Host] {rt : Runtime} {S L k : Nat} {σ : RtState} {xs : List Nat} {m0 : MachineData}
  {g : Nat → BitVec 64} {st st' : MachineState}

omit [Host] in
theorem lp_regions [Kraken.Labels] {g' : Nat → BitVec 64} {pl n : Nat} (e18 : g' 18 = gotAddr "memcpy")
    (e20 : g' 20 = off (reg m0 .rdi) (8 * pl)) (e25 : g' 25 = off (reg m0 .rdi) (8 * (pl + 4 * (n / 8))))
    (e26 : g' 26 = off (reg m0 .rdi) (8 * (pl + 7 * (n / 8)))) :
    lp.regions g' = (g' 17, F + 8) :: (lpK pl n).map fun κ => (κ.addr m0, κ.size) := by
  show [(g' 17, F + 8), (g' 18, 8), (g' 20, 8), (g' 25, 8), (g' 26, 8)] = _
  rw [e18, e20, e25, e26]; rfl

/-- **`lp`'s regions**: the GOT slot, the candidates `v[0]`, `v[4 (n / 8)]`, `v[7 (n / 8)]` of `cur`, born. -/
theorem lp_regOk (hpre : Pre rt S L σ xs m0) {g' : Nat → BitVec 64} {pre cur : List Nat}
    (hlen : pre.length + cur.length = xs.length) (h33 : 33 ≤ cur.length) (e18 : g' 18 = gotAddr "memcpy")
    (e20 : g' 20 = off (reg m0 .rdi) (8 * pre.length))
    (e25 : g' 25 = off (reg m0 .rdi) (8 * (pre.length + 4 * (cur.length / 8))))
    (e26 : g' 26 = off (reg m0 .rdi) (8 * (pre.length + 7 * (cur.length / 8)))) :
    (∀ r, 1 ≤ r → ∀ b n, (lp.regions g')[r]? = some (b, n) → RegOk 8 F S σ xs m0 lp r b n) ∧
    (∀ r r2 b n b2 n2, 1 ≤ r → 1 ≤ r2 → r ≠ r2 → (lp.regions g')[r]? = some (b, n) →
      (lp.regions g')[r2]? = some (b2, n2) → (r ∉ lp.ro ∨ r2 ∉ lp.ro) → Apart b n b2 n2) := by
  refine regs_ok hpre (lp_regions e18 e20 e25 e26) (fun κ hκ => ?_) (fun r κ h => ?_) (lpK_dis h33)
  · simp only [lpK, List.mem_cons, List.not_mem_nil, or_false] at hκ
    rcases hκ with rfl | rfl | rfl | rfl <;> first | trivial | exact ⟨by decide, by omega⟩
  · rw [show lp.born = [2, 3, 4] from rfl]
    rcases r with _ | _ | _ | _ | r <;> simp [lpK] at h <;> subst h <;> simp [RK.born]

/-- `lp`'s candidates, from its aliases. -/
theorem lp_cand {P : (Nat → BitVec 64) → MachineData → Prop} (hA : AtQ 8 F k S σ xs m0 lp P g st) {n : Nat}
    (h21 : g 21 = BitVec.ofNat 64 n) (hn : n < 2 ^ 60) :
    g 25 = g 20 + BitVec.ofNat 64 (8 * (4 * (n / 8))) ∧ g 26 = g 20 + BitVec.ofNat 64 (8 * (7 * (n / 8))) := by
  have h3 := hA.m.aliases vB 3 0 rfl
  have h4 := hA.m.aliases vC 4 0 rfl
  have b3 : (lp.envAt k g st.data).base 3 = g 25 := rfl
  have b4 : (lp.envAt k g st.data).base 4 = g 26 := rfl
  rw [b3, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at h3
  rw [b4, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at h4
  exact ⟨h3.symm.trans (ev_vB (n := .var 21) rfl h21 hn), h4.symm.trans (ev_vC (n := .var 21) rfl h21 hn)⟩

/-- **The pivot below `64` elements**: `v[0]`, `v[4 (n / 8)]` or `v[7 (n / 8)]`, as an offset. -/
theorem lp_piv {n : Nat} (h21 : g 21 = BitVec.ofNat 64 n) (hn : n < 2 ^ 60) (h33 : 33 ≤ n) {x : Sym}
    (hx : pick3U x = true) : ∃ i, i < n ∧ x.eval (lp.envAt k g st.data) = BitVec.ofNat 64 (8 * i) := by
  set EE := lp.envAt k g st.data
  obtain ⟨c1, c2, rfl⟩ : ∃ c1 c2, x = .bin .sub .W64 (.ite c1 (.var 20) (.ite c2 vC vB)) (.var 20) := by
    unfold pick3U at hx
    split at hx
    next c1 a c2 b c d =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hx
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hx
      exact ⟨_, _, rfl⟩
    · cases hx
  have hB := ev_vB (E := EE) (v := .var 20) (n := .var 21) rfl h21 hn
  have hC := ev_vC (E := EE) (v := .var 20) (n := .var 21) rfl h21 hn
  have hite : (Sym.ite c1 (.var 20) (.ite c2 vC vB)).eval EE =
      if c1.eval EE then g 20 else if c2.eval EE then vC.eval EE else vB.eval EE := rfl
  have h20 : (Sym.var 20).eval EE = g 20 := rfl
  rw [QsL.ev_sub, hite, h20]
  by_cases h1 : c1.eval EE = true
  · simp only [h1, ↓reduceIte]; exact ⟨0, by omega, by rw [BitVec.sub_self, Nat.mul_zero]⟩
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : c2.eval EE = true
    · simp only [h2, ↓reduceIte]
      rw [vC, hC, BitVec.add_comm, h20, BitVec.add_sub_cancel]
      exact ⟨7 * (n / 8), by omega, rfl⟩
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      rw [vB, hB, BitVec.add_comm, h20, BitVec.add_sub_cancel]
      exact ⟨4 * (n / 8), by omega, rfl⟩

/-- Where the pivot's choice goes: the ancestor test, or the pivot's swap without an ancestor pivot; ghost 21 `n`. -/
def PivNext (k S L : Nat) (rt : Runtime) (σ : RtState) (xs : List Nat) (m0 : MachineData) (n : BitVec 64)
    (st : MachineState) : Prop :=
  (∃ b z g, AtQ 8 F k S σ xs m0 (an b z) (PPv rt S L σ xs m0 b z) g st ∧ g 21 = n) ∨
    ∃ z g, AtQ 8 F k S σ xs m0 (pz z) (PPz rt S L σ xs m0 z) g st ∧ g 21 = n

/-- Where the loop's head goes: the function's end, `m3`, or the pivot's cuts; ghost 21 `n`. -/
def LpNext (k S L : Nat) (rt : Runtime) (σ : RtState) (xs : List Nat) (m0 : MachineData) (n : BitVec 64)
    (st : MachineState) : Prop :=
  DonePS NoStop UsizeAt 8 Le rt S σ xs m0 st ∨
    (∃ g, AtQ 8 F k S σ xs m0 m3 (PM3 UsizeAt 8 Le rt S L σ xs m0) g st ∧ g 21 = n) ∨
    PivNext k S L rt σ xs m0 n st

omit [Host] in
theorem an_i (b z : Bool) : (an b z).i = 470 := by cases b <;> cases z <;> rfl

omit [Host] in
theorem pz_i (z : Bool) : (pz z).i = 517 := by cases z <;> rfl

/-- **A leaf after the pivot's choice** at the ancestor test's directive (an ancestor pivot) or the pivot's swap's
(none), the pivot `cur[i]` at the offset `piv` gives: into `an b z` or `pz z`. -/
theorem piv_leaf (hpre : Pre rt S L σ xs m0) (hS : F ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : AtQ 8 F k S σ xs m0 A P g st) (hA0 : A.rs[0]? = some (17, F + 8)) (hA1 : A.rs[1]? = some (18, 8))
    (hAl : A.labels = labels0) (hAd : ∀ q ∈ A.dirty, q = (0, 0, F)) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) {lim : List (Nat × Nat × Nat)}
    (hl : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ F) (hdf : st.data.df = false) {σc : RtState} {pre cur : List Nat}
    (hrt : RtNow 8 rt S σ xs m0 σc st.data) (hloop : Loop UsizeAt 8 Le xs m0 g st.data pre cur)
    (h33 : 33 ≤ cur.length) (hL : Lim L g) (hz0 : 0 < (g 22).toNat) {piv : Sym → Bool}
    (hpv : ∀ x, piv x = true → ∃ j < cur.length, x.eval (A.envAt k g st.data) = BitVec.ofNat 64 (8 * j))
    (hfa : ∀ b z, sv (σOf (an b z) Sy) 24 = sv (σOf (an false false) Sy) 24)
    (hfp : ∀ z, sv (σOf (pz z) Sy) 24 = sv (σOf (pz false) Sy) 24) {i0 : Nat}
    (hpc : st'.pc = Host.addrOf (k + i0))
    (h : (i0 = 470 ∧ g 23 ≠ 0 ∧ ∀ b z, edgeOk2 (σOf (an b z) Sy) A (an b z) 2 Sy lim = true ∧
        QsL.σPiv (σOf (an b z) Sy) piv = true ∧ QsL.al29 (an b z) (σOf (an b z) Sy) = true) ∨
      (i0 = 517 ∧ g 23 = 0 ∧ ∀ z, edgeOk2 (σOf (pz z) Sy) A (pz z) 2 Sy lim = true ∧
        QsL.σPiv (σOf (pz z) Sy) piv = true ∧ QsL.al29 (pz z) (σOf (pz z) Sy) = true)) :
    PivNext k S L rt σ xs m0 (g 21) st' := by
  rcases h with ⟨rfl, ha, he⟩ | ⟨rfl, ha, he⟩
  · obtain ⟨-, hσ0, -⟩ := he false false
    obtain ⟨j, hj, ej⟩ := hpv _ (QsL.σPiv_parts hσ0).2.2.2.2
    obtain ⟨hok, hσ, h29⟩ := he (decide (pre ≠ [])) (decide (j = 0))
    refine .inl ⟨_, _, _, into_an hpre hS hA hA0 hA1 hAl hAd hm (by rw [hpc, an_i]) hok hl hσ h29 hdf hrt hloop h33
      hL hz0 hj (by rw [hfa]; exact ej) ha (by simp) (by simp), ?_⟩
    show (sv _ 21).eval _ = _
    rw [(QsL.σPiv_parts hσ).2.1]; rfl
  · obtain ⟨-, hσ0, -⟩ := he false
    obtain ⟨j, hj, ej⟩ := hpv _ (QsL.σPiv_parts hσ0).2.2.2.2
    obtain ⟨hok, hσ, h29⟩ := he (decide (j = 0))
    refine .inr ⟨_, _, into_pz hpre hS hA hA0 hA1 hAl hAd hm (by rw [hpc, pz_i]) hok hl hσ h29 hdf hrt hloop h33
      hL hz0 hj (by rw [hfp]; exact ej) ha (by simp), ?_⟩
    show (sv _ 21).eval _ = _
    rw [(QsL.σPiv_parts hσ).2.1]; rfl

end

theorem okLpAn (b z : Bool) : edgeOk2 (σOf (an b z) wLp.S2) lp (an b z) 2 wLp.S2 (limOf lp) = true := by
  cases b <;> cases z
  exacts [okLpAnEP, okLpAnEZ, okLpAnBP, okLpAnBZ]

theorem okLpPz (z : Bool) : edgeOk2 (σOf (pz z) wLp.S2) lp (pz z) 2 wLp.S2 (limOf lp) = true := by
  cases z
  exacts [okLpPzP, okLpPzZ]

theorem okM3An (b z : Bool) : edgeOk2 (σOf (an b z) wM3.S0) m3 (an b z) 2 wM3.S0 (limOf m3) = true := by
  cases b <;> cases z
  exacts [okM3AnEP, okM3AnEZ, okM3AnBP, okM3AnBZ]

theorem okM3Pz (z : Bool) : edgeOk2 (σOf (pz z) wM3.S0) m3 (pz z) 2 wM3.S0 (limOf m3) = true := by
  cases z
  exacts [okM3PzP, okM3PzZ]

theorem limOf_lp : limOf lp = [(0, 0, F)] := by decide

theorem limOf_m3 : limOf m3 = [(0, 0, F)] := by decide

theorem frame_lim {l : List (Nat × Nat × Nat)} (h : l = [(0, 0, F)]) : ∀ q ∈ l, q.1 = 0 ∧ q.2.2 ≤ F := by
  subst h; intro q hq; rw [List.mem_singleton] at hq; subst hq; exact ⟨rfl, le_rfl⟩

section
variable [Kraken.Labels] {E : Env} {cs : List (SBool × Bool)}

/-- The limit not spent. -/
theorem lim_pos (hc : CondsOk E cs) (h : (QsL.limZ, false) ∈ cs) (h1 : (E.vars 22).toNat < 2 ^ 32) :
    0 < (E.vars 22).toNat := by
  have := condsOk_mem hc h
  rw [QsL.limZ, QsL.cond_lim0 (.var 22) h1] at this
  exact Nat.pos_of_ne_zero (of_decide_eq_false this)

/-- The ancestor pivot's test. -/
theorem anc_test (hc : CondsOk E cs) {b : Bool} (h : (QsL.ancZ, b) ∈ cs ∨ (.not QsL.ancZ, !b) ∈ cs) :
    (E.vars 23 = 0 ↔ b = true) := by
  have hz : QsL.ancZ.eval E = b := by
    rcases h with h | h
    · exact condsOk_mem hc h
    · have := condsOk_mem hc h
      simp only [ev_not] at this
      cases hb : b <;> rw [hb] at this <;> simpa using this
  rw [QsL.ancZ, QsL.cond_zero] at hz
  rw [← hz]
  exact ⟨fun h => decide_eq_true h, fun h => of_decide_eq_true h⟩

end

section
variable [Host] {rt : Runtime} {S L k : Nat} {σ : RtState} {xs : List Nat} {m0 : MachineData}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **The loop's head**: the limit spent, `heapsort`'s tail call; from `64` elements, `median3_rec`; else the pivot
the median of the candidates, into the ancestor test or the pivot's swap. -/
theorem lp_step (hp : Placed code k) (hpre : Pre rt S L σ xs m0) (hS : F ≤ S) {S' : Nat} (hS' : S' + F ≤ S)
    {n1 : Nat} (hn1 : xs.length ≤ n1) (hheap : UnstableS NoStop heapsortUsizeLabel rt S UsizeAt 8 1 n1 Le)
    (hm3 : Median3S NoStop median3UsizeLabel rt S' UsizeAt 8)
    (hA : AtQ 8 F k S σ xs m0 lp (PLp UsizeAt 8 Le rt S L σ xs m0) g st) :
    Eventually (step1 Host.exe) (LpNext k S L rt σ xs m0 (g 21)) st := by
  obtain ⟨hdf, h33, ⟨hL1, hL2⟩, σc, pre, cur, hrt, hv, hperm, hdone, e20, e21, hanc⟩ := hA.p
  have hlb := len_bound hpre
  have hend := slice_end hpre.1.1
  have hlen : pre.length + cur.length = xs.length := by simpa using hperm.length_eq
  have hN : cur.length < 2 ^ 60 := by omega
  have hc33 : 33 ≤ cur.length := by
    rw [e21, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h33; exact h33
  obtain ⟨e25, e26⟩ := lp_cand hA e21 hN
  have hA0 : lp.rs[0]? = some (17, F + 8) := rfl
  have hA1 : lp.rs[1]? = some (18, 8) := rfl
  have hAd : ∀ q ∈ lp.dirty, q = (0, 0, F) := cut_dirty'
  have hlimF := frame_lim limOf_lp
  have e18 := base_got hA hA1 rfl
  have hregs := (lp_regOk (S := S) (σ := σ) hpre hlen hc33 e18 e20
    (by rw [e25, e20, off, off, addr_add, Nat.mul_add]) (by rw [e26, e20, off, off, addr_add, Nat.mul_add])).1
  set EE := lp.envAt k g st.data with hEE
  have v21 : EE.vars 21 = BitVec.ofNat 64 cur.length := e21
  refine At2.walk hp hA wLp ⟨trivial, rfl, trivial, trivial, trivial⟩ ⟨?_, ?_, ?_, ?_, trivial⟩
  · -- `heapsort`
    intro st' ⟨hm, _, hpc⟩
    obtain ⟨hrdi, hrsi⟩ := fLpH
    have hw' := ww_of_tailOk okLpHeap
    obtain ⟨-, -, hrtf⟩ := leaf_so hpre hS hA hA0 hAd hm hw' (fun q hq => .inl (hlimF q hq))
    have hv' := leaf_keep usizeAt_local hpre hS hA hA0 hm hw' hlimF hperm.length_eq hv
    exact Eventually.mono (tail_sort usizeAt_local usizeAt_mapped (by decide) hheap hpre hA hm hpc okLpHeap
      (hrtf hrt) hv' hperm hdone ((hm.regs .rdi _ hrdi).trans e20) ((hm.regs .rsi _ hrsi).trans e21) (by omega)
      (by omega) ((Coarsen.df_leaf hm).trans hdf)) fun _ h => .inl h
  · -- `median3_rec`
    intro st' ⟨hm, hc, hpc⟩
    obtain ⟨rsp, rdi, rsi, rdx, rcx, hσ⟩ := fLpM
    have hz : 0 < (g 22).toNat := lim_pos hc (by simp [QsL.limZ]) hL1
    have hw' := ww_of_callOk2 okLpM3
    obtain ⟨-, hk1, hrtf⟩ := leaf_so hpre hS hA hA0 hAd hm hw' (fun q hq => .inl (hlimF q hq))
    have hv' := leaf_keep usizeAt_local hpre hS hA hA0 hm hw' hlimF hperm.length_eq hv
    have hk01 : KeptRel (rtRel σ.own) m0.dmem st'.data.dmem := hA.kept.trans hk1
    have hrsp : rspOf st'.data = rspOf m0 - BitVec.ofNat 64 F := by
      rw [show rspOf st'.data = _ from hm.regs .rsp _ rsp]
      show EE.base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq (show EE.regions[0]? = some (g 17, F + 8) from rfl), show BitVec.ofInt 64 0 = 0#64 from rfl,
        BitVec.add_zero, base_fr hA]
    have hrt1 := hrtf hrt
    have hreg := hrt1.region hpre hrsp hS' (j := pre.length) (n := cur.length) (by omega)
    have hq : (reg st'.data .rcx).toNat = cur.length / 8 := by
      rw [show reg st'.data .rcx = _ from hm.regs .rcx _ rcx, show (q8Of (Sym.var 21)).eval EE = BitVec.ofNat 64 (cur.length / 8) from QsL.ev_q8 (a := .var 21) v21 (by omega),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hcur : ElemsAt UsizeAt 8 st'.data.dmem (g 20) cur := by
      rw [e20]; exact (ElemsAt.append.mp hv').2
    have hPc : Median3Pre rt S' σc UsizeAt 8 cur (g 20) st'.data := by
      refine ⟨hrt1.rtPre hpre hk01 hrsp hS', hcur, by rw [hq]; omega, fun p hp => ?_, by
        rw [e20, off, toNat_add_ofNat _ _ (by omega)]; omega, ⟨fun r hr => ?_, List.pairwise_singleton _ _⟩,
        (Coarsen.df_leaf hm).trans hdf⟩
      · rw [hq]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨0, by omega, by rw [show reg st'.data .rdi = _ from hm.regs .rdi _ rdi]; simp [off]⟩
        · refine ⟨4 * (cur.length / 8), by omega, ?_⟩
          rw [show reg st'.data .rsi = _ from hm.regs .rsi _ rsi, vB, ev_vB (n := .var 21) rfl v21 hN]; rfl
        · refine ⟨7 * (cur.length / 8), by omega, ?_⟩
          rw [show reg st'.data .rdx = _ from hm.regs .rdx _ rdx, vC, ev_vC (n := .var 21) rfl v21 hN]; rfl
      · rw [List.mem_singleton] at hr
        subst hr
        rw [e20]
        exact ⟨hreg.1, fun i hi => hreg.2.1 i hi, hreg.2.2⟩
    refine Eventually.mono (call_at (B := m3)
      (P' := fun g' d => PM3 UsizeAt 8 Le rt S L σ xs m0 g' d ∧ g' 21 = g 21) hpre hS hS' hA hA0 hAd hregs hrt
      rfl rfl (fun _ _ q hq => by cases hq) rfl hm hrsp hpc (hm3 σc cur (g 20)) hPc rfl okLpM3
      (fun q hq => .inl (hlimF q hq)) (G := fun _ => False) (fun _ h => h.elim)
      (fun _ _ _ _ _ _ _ (h : False) => h.elim) (fun a ⟨q, hq, _⟩ => nomatch hq)
      (fun d2 ⟨hpost, _, hdf2⟩ => ⟨σc, hpost, rfl, fun _ h => h.elim, hdf2⟩)
      (fun d2 σc' hq2 hrt2 hpost hdf2 => ?_)) fun st2 h => ?_
    · obtain ⟨-, ⟨i, hi, hrax⟩, -⟩ := hq2
      obtain ⟨t20, t21, t22, t23⟩ := QsL.σHas_eq hσ
      have gk : ∀ j, j ≠ 28 → sv (σOf m3 wLp.S1 [28]) j = .var j →
          gC (σOf m3 wLp.S1 [28]) [(.rax, 28)] [] EE d2 j = g j := fun j hj h => by
        rw [QsL.gC28_other hj, h]; rfl
      have g20 := gk 20 (by decide) t20
      have g21 := gk 21 (by decide) t21
      have g22 := gk 22 (by decide) t22
      have g23 := gk 23 (by decide) t23
      have hvd2 : ElemsAt UsizeAt 8 d2.dmem (reg m0 .rdi) (pre ++ cur) :=
        ElemsAt.of_eq usizeAt_local hv' fun t ht => hrt1.keep hpre hrsp hS' hk01 hpost (by
          unfold Sl
          simp only [List.length_append] at ht
          rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
          omega) id
      refine ⟨⟨⟨hdf2, ?_, ?_, σc', pre, cur, hrt2, hvd2, hperm, hdone, ?_, ?_, ?_⟩, by rw [g22]; exact hz, i, ?_, ?_⟩,
        g21⟩
      · rw [g21]; exact h33
      · show (gC _ _ _ EE d2 22).toNat < _ ∧ (gC _ _ _ EE d2 22).toNat ≤ L
        rw [g22]; exact ⟨hL1, hL2⟩
      · rw [g20]; exact e20
      · rw [g21]; exact e21
      · rw [g23]; exact hanc
      · rw [g21, e21, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hi
      · rw [QsL.gC28, g20]; exact hrax
    · rcases h with ⟨g', hA2⟩ | h
      · exact .inr (.inl ⟨g', AtQ.withP hA2 hA2.p.1, hA2.p.2⟩)
      · exact .inl (.inr h)
  · -- no ancestor pivot
    intro st' ⟨hm, hc, hpc⟩
    have hz : 0 < (g 22).toNat := lim_pos hc (by simp [QsL.limZ]) hL1
    have ha := (anc_test hc (b := true) (.inl (by simp [QsL.ancZ]))).mpr rfl
    exact .done _ (.inr (.inr (piv_leaf hpre hS hA hA0 hA1 rfl hAd hm hlimF hdf hrt
      ⟨hv, hperm, hdone, e20, e21, hanc⟩ hc33 ⟨hL1, hL2⟩ hz (piv := pick3U) (fun x hx => lp_piv e21 hN hc33 hx)
      (fun b z => fAnPv b z _ rfl) fPzPv hpc
      (.inr ⟨rfl, ha, fun z => ⟨okLpPz z, (fLpPz z).1, (fLpPz z).2⟩⟩))))
  · -- an ancestor pivot
    intro st' ⟨hm, hc, hpc⟩
    have hz : 0 < (g 22).toNat := lim_pos hc (by simp [QsL.limZ]) hL1
    have ha : g 23 ≠ 0 := fun h => by
      have := (anc_test hc (b := false) (.inl (by simp [QsL.ancZ]))).mp h; cases this
    exact .done _ (.inr (.inr (piv_leaf hpre hS hA hA0 hA1 rfl hAd hm hlimF hdf hrt
      ⟨hv, hperm, hdone, e20, e21, hanc⟩ hc33 ⟨hL1, hL2⟩ hz (piv := pick3U) (fun x hx => lp_piv e21 hN hc33 hx)
      (fun b z => fAnPv b z _ rfl) fPzPv hpc
      (.inl ⟨rfl, ha, fun b z => ⟨okLpAn b z, (fLpAn b z).1, (fLpAn b z).2⟩⟩))))

/-- **After `median3_rec`**: its result `cur[i]` the pivot, into the ancestor test or the pivot's swap. -/
theorem m3_step (hp : Placed code k) (hpre : Pre rt S L σ xs m0) (hS : F ≤ S)
    (hA : AtQ 8 F k S σ xs m0 m3 (PM3 UsizeAt 8 Le rt S L σ xs m0) g st) :
    Eventually (step1 Host.exe) (PivNext k S L rt σ xs m0 (g 21)) st := by
  obtain ⟨⟨hdf, h33, hL, σc, pre, cur, hrt, hloop⟩, hz, i, hi, e28⟩ := hA.p
  have hlb := len_bound hpre
  have hlen : pre.length + cur.length = xs.length := by simpa using hloop.2.1.length_eq
  have hil : i < cur.length := by
    rw [hloop.2.2.2.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hi; exact hi
  have hc33 : 33 ≤ cur.length := by
    rw [hloop.2.2.2.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h33; exact h33
  have hA0 : m3.rs[0]? = some (17, F + 8) := rfl
  have hA1 : m3.rs[1]? = some (18, 8) := rfl
  have hAd : ∀ q ∈ m3.dirty, q = (0, 0, F) := cut_dirty'
  set EE := m3.envAt k g st.data with hEE
  have ej : ∀ x : Sym, QsL.m3Off x = true → ∃ j < cur.length, x.eval EE = BitVec.ofNat 64 (8 * j) :=
    fun x hx => by
      simp only [QsL.m3Off, beq_iff_eq] at hx
      subst hx
      refine ⟨i, hil, ?_⟩
      rw [QsL.ev_sub]
      show g 28 - g 20 = _
      rw [e28, off, BitVec.add_comm, BitVec.add_sub_cancel]
  refine At2.walk hp hA wM3 ⟨trivial, trivial, trivial⟩ ⟨?_, ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    have ha : g 23 ≠ 0 := fun h => by
      have := (anc_test hc (b := false) (.inr (by simp [QsL.ancZ]))).mp h; cases this
    exact .done _ (piv_leaf hpre hS hA hA0 hA1 rfl hAd hm (frame_lim limOf_m3) hdf hrt hloop hc33 hL hz ej
      fM3AnPv fM3PzPv hpc (.inl ⟨rfl, ha, fun b z => ⟨okM3An b z, (fM3An b z).1, (fM3An b z).2⟩⟩))
  · intro st' ⟨hm, hc, hpc⟩
    have ha := (anc_test hc (b := true) (.inr (by simp [QsL.ancZ]))).mpr rfl
    exact .done _ (piv_leaf hpre hS hA hA0 hA1 rfl hAd hm (frame_lim limOf_m3) hdf hrt hloop hc33 hL hz ej
      fM3AnPv fM3PzPv hpc (.inr ⟨rfl, ha, fun z => ⟨okM3Pz z, (fM3Pz z).1, (fM3Pz z).2⟩⟩))

end

end

end ProverAsm.Bus.X64.Sort.QsU
