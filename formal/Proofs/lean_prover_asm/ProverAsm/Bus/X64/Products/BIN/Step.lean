module

public import ProverAsm.Bus.X64.Products.R.Exit
public import ProverAsm.Bus.X64.Products.BIN.Facts

/-!
# `gkr::prove_products_with`: the layers' loop's head

- `PHd`: at `BIN.hd` (`.LBB384_179`, from the loop's head or after the binary layer), `PLoop` and R12
  `24 layer - 8` (ghost 154);
- `lp_hd`: `lp → BIN.hd`, the loop's head's words.
-/

namespace ProverAsm.Bus.X64.Products.R

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

set_option Elab.async false

@[expose] public section

/-- **At `BIN.hd`**: `PLoop`, and R12 (ghost 154) `24 layer - 8`, the offset of the layer below's
`Vec` past its first word. -/
def PHd [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (T : Nat)
    (pool wp cell dtpoff : BitVec 64) (sc : Scratches) (a : ProductsArgs) (s : GkrState) (sp : Sponge)
    (bytes : List UInt8) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PLoop rt S σ0 m0 T pool wp cell dtpoff sc a s sp bytes g d ∧ g 154 + 8#64 = g 152 * 24#64

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

omit [Host] in
theorem hdσ_keep [Kraken.Labels] {env : Env} {x : Sym} {j : Nat} (hj : j ≠ 154) :
    gOf [(154, x), (153, .var 153)] env j = env.vars j := by
  by_cases h : j = 153
  · subst h; simp [gOf, sv, List.lookup, Sym.eval]
  · have e : ([(154, x), (153, .var 153)] : List (Nat × Sym)).lookup j = none := by
      simp [List.lookup, show (j == 154) = false by simpa using hj, show (j == 153) = false by simpa using h]
    simp [gOf, sv, e, Sym.eval]

/-- **`lp → BIN.hd`**: R12 `24 layer - 8`, RBX the point's length; the leaf writes only the stack, not
the values at 2944. -/
theorem lp_hd (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {s : GkrState} {sp : Sponge} {bytes : List UInt8} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) lp
      (fun g d => Base m0 g d ∧ PLoop rt S σ0 m0 T pool wp cell dtpoff sc a s sp bytes g d) g st)
    (hm : Match (lp.envAt k g st.data) BIN.wkLp.S0 st'.data) (hpc : st'.pc = Host.addrOf (k + BIN.hd.i)) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) BIN.hd
      (fun g d => Base m0 g d ∧ PHd rt S σ0 m0 T pool wp cell dtpoff sc a s sp bytes g d)
      (gOf (srcσ BIN.wkLp.S0 BIN.σLpHd) (lp.envAt k g st.data)) st' := by
  have hb := hA.p.1
  obtain ⟨hpr, h0, hD, h153', hv, hpar, hlen, hcap, hv3⟩ := hA.p.2
  have hfx := hA.fixed
  have hAs : Std lp := cut2_std
  let env := lp.envAt k g st.data
  let g' := gOf (srcσ BIN.wkLp.S0 BIN.σLpHd) env
  have hg : ∀ j, j ≠ 154 → g' j = g j := fun j hj => by
    show gOf (srcσ BIN.wkLp.S0 BIN.σLpHd) env j = _
    rw [BIN.lpHd.1]; exact hdσ_keep hj
  have hgg : ∀ j, BaseG j → g' j = g j := fun j hj => gOf_base (by rw [BIN.lpHd.1]; decide) hj
  have hso := hm.sameOutside_within hA.wf BIN.lpHd.2.1
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hR : ∀ x, InLim env stk x → scratchRet m0 S x := fun x h =>
    E.stackLim_scratch hpre hS hAs hfx hb (by decide) h
  have hb' : Base m0 g' st'.data := Base.next hgg hb (hm.df.trans hb.df)
  have hpr' := PR.stack hpre hpr hb'
      (fun j hj => hg j (by
        rcases hj with rfl | rfl | ⟨t, rfl⟩ | hj | rfl
        · decide
        · decide
        · fin_cases t <;> decide
        · omega
        · decide))
      hso hk hR (X := fun σ g d => PointAt S σ0 m0 T sc a (g 150) (g 151) s.point σ g d) fun σ _ hcb hx => by
        rw [hg 150 (by decide), hg 151 (by decide)]
        exact PointAt.stack hx hso hk hR (psHdr_not hpre fun x h => .inl (hR x h)) hcb
  have h8 : env.regions[8]? = some (g 24, 3072) := by
    rw [show env.regions = lp.regions g from rfl, hAs.region g (by decide)]; rfl
  /- the values at 2944, unwritten -/
  have hv' : EsAt st'.data.dmem (g' 24 + BitVec.ofNat 64 2944) s.values := by
    rw [hgg 24 (.inl (by omega))]
    refine ⟨hv.1, fun i hi => ?_⟩
    have hi' : i < 72 := by rw [esBytes_length, hv3] at hi; exact hi
    rw [addr_add, hm.mem 8 (g 24) 3072 h8 (2944 + i) (by omega)]
    unfold memByte
    rw [BIN.lpHd.2.2 i hi', ← addr_add]
    exact hv.2 i hi
  have hps := ps_mem (m0 := m0) (a := a)
  have h3 : g 3 = reg m0 .rdx := hfx.regs .rdx
  have hnw3 : (reg m0 .rdx).toNat + 288 ≤ 2 ^ 64 := (region_ok hpre hps).1
  have hreg0 : env.regions[own 0]? = some (g 3, 288) := regions_some (show lp.rs[own 0]? = some (3, 288) from rfl)
  have h152 : gOf (srcσ BIN.wkLp.S0 BIN.σLpHd) (lp.envAt k g st.data) 152 = g 152 := hg 152 (by decide)
  have h153 : gOf (srcσ BIN.wkLp.S0 BIN.σLpHd) (lp.envAt k g st.data) 153 = g 153 := hg 153 (by decide)
  have h150 : gOf (srcσ BIN.wkLp.S0 BIN.σLpHd) (lp.envAt k g st.data) 150 = g 150 := hg 150 (by decide)
  refine pstep hpre hS hAs cut2_std hA hm hpc BIN.okLpHd (by rw [BIN.lpHd.1]; decide) (fun q hq => ?_) (fresh2_none (by decide))
    (ps_alias rfl rfl) (fun q hq => absurd hq (by
      rw [List.drop_eq_nil_of_le (by simp [cut2, alignB, constAl, consts_length])]
      exact List.not_mem_nil))
    ⟨⟨hpr', by rw [h152]; exact h0, by rw [h152]; exact hD, by rw [h153]; exact h153', hv',
      by rw [h152]; exact hpar, by rw [h152]; exact hlen, by rw [h152, h150]; exact hcap, hv3⟩, ?_⟩
  · -- the writes: the stack, `IN_TASK`'s byte, the `ProverState`
    simp only [show lp.dirty.tail = [(24, 0, 1)] from rfl, lims, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact .inr fun x h => .inl (task_dirty (cut3_task g) (cut3_task _) (by decide) (hg taskG (by decide)) h)
    · exact .inl rfl
    · exact .inl rfl
    · refine .inr fun x ⟨q, hq, b, sz, hrb, h1, h2⟩ => .inr (.inr ?_)
      obtain rfl := List.mem_singleton.mp hq
      rw [hreg0] at hrb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
      rw [h3] at h1 h2
      exact ⟨_, hps, (inRange_iff hnw3).mpr ⟨by simp only at h1; omega, by simp only at h2; omega⟩⟩
    · exact .inr fun x ⟨q, hq, b, sz, hrb, _⟩ => by
        obtain rfl := List.mem_singleton.mp hq
        exact absurd (regions_lt (B := lp) hrb) (by decide)
  · -- R12: `3 layer · 8 - 8`
    show gOf (srcσ BIN.wkLp.S0 BIN.σLpHd) env 154 + 8#64 = gOf (srcσ BIN.wkLp.S0 BIN.σLpHd) env 152 * 24#64
    rw [h152, BIN.lpHd.1]
    show (g 152 + g 152 * 2#64) * 8#64 + 18446744073709551608#64 + 8#64 = g 152 * 24#64
    rw [BitVec.add_assoc, show (18446744073709551608#64 : BitVec 64) + 8#64 = 0#64 from rfl, BitVec.add_zero,
      show (2#64 : BitVec 64) = 2 from rfl, show (8#64 : BitVec 64) = 8 from rfl, show (24#64 : BitVec 64) = 24 from rfl]
    ring

end

end

end ProverAsm.Bus.X64.Products.R
