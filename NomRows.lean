module

public import Origin
public import Starting.Homogeneous

@[expose] public section
noncomputable section
namespace C2.Transfer.Nominal
open Closing Closing.Angular Closing.Analytic.Polar
open Starting.Quadrics
open Starting.Concrete
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
variable (τ ρ c L : ℝ) (s : Closing.Concrete.V)
def outputAt (i : Test) :=
  quadG (lifts (base τ ρ c L)) (embed (s.1,s.2.1.ofLp,s.2.2.ofLp)) i
def old := Starting.Homogeneous.system ρ τ c 150 L s

theorem row1 : outputAt τ ρ c L s .r1 = ↑(old τ ρ c L s).1.1.1 := by
  simp only [outputAt,quadG,project,lifts,base,sel,Pi.add_apply,Complex.ofReal_add,add_mul,Finset.sum_add_distrib]
  simp [Pi.single_apply,apply_ite Complex.ofReal,ite_mul]
  simp only [inputQuadrics,entry,forms,output,liftD,embed,writeSlots,contact,gRow,fRow,gBase,fBase,
    baseRow,a₀,a₁,a₂,digit,piD,center,yrow,Closing.Analytic.Polar.Xi,aux,Wa,Closing.Analytic.Polar.V,
    fullL₁,fullL₂,fullK₁,fullK₂,formL,formW,formK,baseL,baseK,baseW,Row.A,Row.F,Row.m,lifts,base]
  simp only [old,Starting.Homogeneous.system,Starting.Homogeneous.first,Starting.Infinity.clock,
    EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,G,xi,Starting.Concrete.L₁,Starting.Concrete.L₂,
    Starting.Concrete.K₁,Starting.Concrete.K₂,Starting.Concrete.J,Gf,Fst,Gl,affine,lin,uG,weighted,
    tab₁,tab₂,Table.m,onTypes,Triple.diff,digitRow,g,r₁,r₂,πd,
    Starting.Concrete.Form.add,Starting.Concrete.Form.sub,Starting.Concrete.Form.mul,
    Starting.Concrete.Form.smul,h,z,coord]
  push_cast
  ring

theorem row2 : outputAt τ ρ c L s .r2 = ↑(old τ ρ c L s).1.1.2.1 := by
  simp only [outputAt,quadG,project,lifts,base,sel,Pi.add_apply,Complex.ofReal_add,add_mul,Finset.sum_add_distrib]
  simp [Pi.single_apply,apply_ite Complex.ofReal,ite_mul]
  simp only [inputQuadrics,entry,forms,output,liftD,embed,writeSlots,contact,gRow,fRow,gBase,fBase,
    baseRow,a₀,a₁,a₂,digit,piD,center,yrow,Closing.Analytic.Polar.Xi,aux,Wa,Closing.Analytic.Polar.V,
    fullL₁,fullL₂,fullK₁,fullK₂,formL,formW,formK,baseL,baseK,baseW,Row.A,Row.F,Row.m,lifts,base]
  simp only [old,Starting.Homogeneous.system,Starting.Homogeneous.first,Starting.Infinity.clock,
    EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,G,xi,Starting.Concrete.L₁,Starting.Concrete.L₂,
    Starting.Concrete.K₁,Starting.Concrete.K₂,Starting.Concrete.J,Gf,Fst,Gl,affine,lin,uG,weighted,
    tab₁,tab₂,Table.m,onTypes,Triple.diff,digitRow,g,r₁,r₂,πd,
    Starting.Concrete.Form.add,Starting.Concrete.Form.sub,Starting.Concrete.Form.mul,
    Starting.Concrete.Form.smul,h,z,coord]
  push_cast
  ring

theorem row3 : outputAt τ ρ c L s .r3 = ↑(old τ ρ c L s).1.1.2.2 := by
  simp only [outputAt,quadG,project,lifts,base,sel,Pi.add_apply,Complex.ofReal_add,add_mul,Finset.sum_add_distrib]
  simp [Pi.single_apply,apply_ite Complex.ofReal,ite_mul]
  simp only [inputQuadrics,entry,forms,output,liftD,embed,writeSlots,contact,gRow,fRow,gBase,fBase,
    baseRow,a₀,a₁,a₂,digit,piD,center,yrow,Closing.Analytic.Polar.Xi,aux,Wa,Closing.Analytic.Polar.V,
    fullL₁,fullL₂,fullK₁,fullK₂,formL,formW,formK,baseL,baseK,baseW,Row.A,Row.F,Row.m,lifts,base]
  simp only [old,Starting.Homogeneous.system,Starting.Homogeneous.first,Starting.Infinity.clock,
    EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,G,xi,Starting.Concrete.L₁,Starting.Concrete.L₂,
    Starting.Concrete.K₁,Starting.Concrete.K₂,Starting.Concrete.J,Gf,Fst,Gl,affine,lin,uG,weighted,
    tab₁,tab₂,Table.m,onTypes,Triple.diff,digitRow,g,r₁,r₂,πd,
    Starting.Concrete.Form.add,Starting.Concrete.Form.sub,Starting.Concrete.Form.mul,
    Starting.Concrete.Form.smul,h,z,coord]
  push_cast
  ring

theorem row4 : outputAt τ ρ c L s .r4 = ↑(old τ ρ c L s).1.2.1.1 := by
  simp only [outputAt,quadG,project,lifts,base,sel,Pi.add_apply,Complex.ofReal_add,add_mul,Finset.sum_add_distrib]
  simp [Pi.single_apply,apply_ite Complex.ofReal,ite_mul]
  simp only [inputQuadrics,entry,forms,output,liftD,embed,writeSlots,contact,gRow,fRow,gBase,fBase,
    baseRow,a₀,a₁,a₂,digit,piD,center,yrow,Closing.Analytic.Polar.Xi,aux,Wa,Closing.Analytic.Polar.V,
    fullL₁,fullL₂,fullK₁,fullK₂,formL,formW,formK,baseL,baseK,baseW,Row.A,Row.F,Row.m,lifts,base]
  simp only [old,Starting.Homogeneous.system,Starting.Homogeneous.first,Starting.Infinity.clock,
    EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,G,xi,Starting.Concrete.L₁,Starting.Concrete.L₂,
    Starting.Concrete.K₁,Starting.Concrete.K₂,Starting.Concrete.J,Gf,Fst,Gl,affine,lin,uG,weighted,
    tab₁,tab₂,Table.m,onTypes,Triple.diff,digitRow,g,r₁,r₂,πd,
    Starting.Concrete.Form.add,Starting.Concrete.Form.sub,Starting.Concrete.Form.mul,
    Starting.Concrete.Form.smul,h,z,coord]
  push_cast
  ring

theorem row5 : outputAt τ ρ c L s .r5 = ↑(old τ ρ c L s).1.2.1.2.1 := by
  simp only [outputAt,quadG,project,lifts,base,sel,Pi.add_apply,Complex.ofReal_add,add_mul,Finset.sum_add_distrib]
  simp [Pi.single_apply,apply_ite Complex.ofReal,ite_mul]
  simp only [inputQuadrics,entry,forms,output,liftD,embed,writeSlots,contact,gRow,fRow,gBase,fBase,
    baseRow,a₀,a₁,a₂,digit,piD,center,yrow,Closing.Analytic.Polar.Xi,aux,Wa,Closing.Analytic.Polar.V,
    fullL₁,fullL₂,fullK₁,fullK₂,formL,formW,formK,baseL,baseK,baseW,Row.A,Row.F,Row.m,lifts,base]
  simp only [old,Starting.Homogeneous.system,Starting.Homogeneous.first,Starting.Infinity.clock,
    EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,G,xi,Starting.Concrete.L₁,Starting.Concrete.L₂,
    Starting.Concrete.K₁,Starting.Concrete.K₂,Starting.Concrete.J,Gf,Fst,Gl,affine,lin,uG,weighted,
    tab₁,tab₂,Table.m,onTypes,Triple.diff,digitRow,g,r₁,r₂,πd,
    Starting.Concrete.Form.add,Starting.Concrete.Form.sub,Starting.Concrete.Form.mul,
    Starting.Concrete.Form.smul,h,z,coord]
  push_cast
  ring

theorem row6 : outputAt τ ρ c L s .r6 = ↑(old τ ρ c L s).1.2.1.2.2 := by
  simp only [outputAt,quadG,project,lifts,base,sel,Pi.add_apply,Complex.ofReal_add,add_mul,Finset.sum_add_distrib]
  simp [Pi.single_apply,apply_ite Complex.ofReal,ite_mul]
  simp only [inputQuadrics,entry,forms,output,liftD,embed,writeSlots,contact,gRow,fRow,gBase,fBase,
    baseRow,a₀,a₁,a₂,digit,piD,center,yrow,Closing.Analytic.Polar.Xi,aux,Wa,Closing.Analytic.Polar.V,
    fullL₁,fullL₂,fullK₁,fullK₂,formL,formW,formK,baseL,baseK,baseW,Row.A,Row.F,Row.m,lifts,base]
  simp only [old,Starting.Homogeneous.system,Starting.Homogeneous.first,Starting.Infinity.clock,
    EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,G,xi,Starting.Concrete.L₁,Starting.Concrete.L₂,
    Starting.Concrete.K₁,Starting.Concrete.K₂,Starting.Concrete.J,Gf,Fst,Gl,affine,lin,uG,weighted,
    tab₁,tab₂,Table.m,onTypes,Triple.diff,digitRow,g,r₁,r₂,πd,
    Starting.Concrete.Form.add,Starting.Concrete.Form.sub,Starting.Concrete.Form.mul,
    Starting.Concrete.Form.smul,h,z,coord]
  push_cast
  ring

theorem row7 : outputAt τ ρ c L s .r7 = ↑(old τ ρ c L s).1.2.2.1 := by
  simp only [outputAt,quadG,project,lifts,base,sel,Pi.add_apply,Complex.ofReal_add,add_mul,Finset.sum_add_distrib]
  simp [Pi.single_apply,apply_ite Complex.ofReal,ite_mul]
  simp only [inputQuadrics,entry,forms,output,liftD,embed,writeSlots,contact,gRow,fRow,gBase,fBase,
    baseRow,a₀,a₁,a₂,digit,piD,center,yrow,Closing.Analytic.Polar.Xi,aux,Wa,Closing.Analytic.Polar.V,
    fullL₁,fullL₂,fullK₁,fullK₂,formL,formW,formK,baseL,baseK,baseW,Row.A,Row.F,Row.m,lifts,base]
  simp only [old,Starting.Homogeneous.system,Starting.Homogeneous.first,Starting.Infinity.clock,
    EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,G,xi,Starting.Concrete.L₁,Starting.Concrete.L₂,
    Starting.Concrete.K₁,Starting.Concrete.K₂,Starting.Concrete.J,Gf,Fst,Gl,affine,lin,uG,weighted,
    tab₁,tab₂,Table.m,onTypes,Triple.diff,digitRow,g,r₁,r₂,πd,
    Starting.Concrete.Form.add,Starting.Concrete.Form.sub,Starting.Concrete.Form.mul,
    Starting.Concrete.Form.smul,h,z,coord]
  push_cast
  ring

theorem row8 : outputAt τ ρ c L s .r8 = ↑(old τ ρ c L s).1.2.2.2.1 := by
  simp only [outputAt,quadG,project,lifts,base,sel,Pi.add_apply,Complex.ofReal_add,add_mul,Finset.sum_add_distrib]
  simp [Pi.single_apply,apply_ite Complex.ofReal,ite_mul]
  simp only [inputQuadrics,entry,forms,output,liftD,embed,writeSlots,contact,gRow,fRow,gBase,fBase,
    baseRow,a₀,a₁,a₂,digit,piD,center,yrow,Closing.Analytic.Polar.Xi,aux,Wa,Closing.Analytic.Polar.V,
    fullL₁,fullL₂,fullK₁,fullK₂,formL,formW,formK,baseL,baseK,baseW,Row.A,Row.F,Row.m,lifts,base]
  simp only [old,Starting.Homogeneous.system,Starting.Homogeneous.first,Starting.Infinity.clock,
    EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,G,xi,Starting.Concrete.L₁,Starting.Concrete.L₂,
    Starting.Concrete.K₁,Starting.Concrete.K₂,Starting.Concrete.J,Gf,Fst,Gl,affine,lin,uG,weighted,
    tab₁,tab₂,Table.m,onTypes,Triple.diff,digitRow,g,r₁,r₂,πd,
    Starting.Concrete.Form.add,Starting.Concrete.Form.sub,Starting.Concrete.Form.mul,
    Starting.Concrete.Form.smul,h,z,coord]
  push_cast
  ring

theorem row9 : outputAt τ ρ c L s .r9 = ↑(old τ ρ c L s).1.2.2.2.2 := by
  simp only [outputAt,quadG,project,lifts,base,sel,Pi.add_apply,Complex.ofReal_add,add_mul,Finset.sum_add_distrib]
  simp [Pi.single_apply,apply_ite Complex.ofReal,ite_mul]
  simp only [inputQuadrics,entry,forms,output,liftD,embed,writeSlots,contact,gRow,fRow,gBase,fBase,
    baseRow,a₀,a₁,a₂,digit,piD,center,yrow,Closing.Analytic.Polar.Xi,aux,Wa,Closing.Analytic.Polar.V,
    fullL₁,fullL₂,fullK₁,fullK₂,formL,formW,formK,baseL,baseK,baseW,Row.A,Row.F,Row.m,lifts,base]
  simp only [old,Starting.Homogeneous.system,Starting.Homogeneous.first,Starting.Infinity.clock,
    EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,G,xi,Starting.Concrete.L₁,Starting.Concrete.L₂,
    Starting.Concrete.K₁,Starting.Concrete.K₂,Starting.Concrete.J,Gf,Fst,Gl,affine,lin,uG,weighted,
    tab₁,tab₂,Table.m,onTypes,Triple.diff,digitRow,g,r₁,r₂,πd,
    Starting.Concrete.Form.add,Starting.Concrete.Form.sub,Starting.Concrete.Form.mul,
    Starting.Concrete.Form.smul,h,z,coord]
  push_cast
  ring

theorem row10 : outputAt τ ρ c L s .r10 = ↑(old τ ρ c L s).2.1 := by
  simp only [outputAt,quadG,project,lifts,base,sel,Pi.add_apply,Complex.ofReal_add,add_mul,Finset.sum_add_distrib]
  simp [Pi.single_apply,apply_ite Complex.ofReal,ite_mul]
  simp only [inputQuadrics,entry,forms,output,liftD,embed,writeSlots,contact,gRow,fRow,gBase,fBase,
    baseRow,a₀,a₁,a₂,digit,piD,center,yrow,Closing.Analytic.Polar.Xi,aux,Wa,Closing.Analytic.Polar.V,
    fullL₁,fullL₂,fullK₁,fullK₂,formL,formW,formK,baseL,baseK,baseW,Row.A,Row.F,Row.m,lifts,base]
  simp only [old,Starting.Homogeneous.system,Starting.Homogeneous.first,Starting.Infinity.clock,
    EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,G,xi,Starting.Concrete.L₁,Starting.Concrete.L₂,
    Starting.Concrete.K₁,Starting.Concrete.K₂,Starting.Concrete.J,Gf,Fst,Gl,affine,lin,uG,weighted,
    tab₁,tab₂,Table.m,onTypes,Triple.diff,digitRow,g,r₁,r₂,πd,
    Starting.Concrete.Form.add,Starting.Concrete.Form.sub,Starting.Concrete.Form.mul,
    Starting.Concrete.Form.smul,h,z,coord]
  push_cast
  ring

theorem row11 : outputAt τ ρ c L s .r11 = ↑(old τ ρ c L s).2.2.1 := by
  simp only [outputAt,quadG,project,lifts,base,sel,Pi.add_apply,Complex.ofReal_add,add_mul,Finset.sum_add_distrib]
  simp [Pi.single_apply,apply_ite Complex.ofReal,ite_mul]
  simp only [inputQuadrics,entry,forms,output,liftD,embed,writeSlots,contact,gRow,fRow,gBase,fBase,
    baseRow,a₀,a₁,a₂,digit,piD,center,yrow,Closing.Analytic.Polar.Xi,aux,Wa,Closing.Analytic.Polar.V,
    fullL₁,fullL₂,fullK₁,fullK₂,formL,formW,formK,baseL,baseK,baseW,Row.A,Row.F,Row.m,lifts,base]
  simp only [old,Starting.Homogeneous.system,Starting.Homogeneous.first,Starting.Infinity.clock,
    EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,G,xi,Starting.Concrete.L₁,Starting.Concrete.L₂,
    Starting.Concrete.K₁,Starting.Concrete.K₂,Starting.Concrete.J,Gf,Fst,Gl,affine,lin,uG,weighted,
    tab₁,tab₂,Table.m,onTypes,Triple.diff,digitRow,g,r₁,r₂,πd,
    Starting.Concrete.Form.add,Starting.Concrete.Form.sub,Starting.Concrete.Form.mul,
    Starting.Concrete.Form.smul,h,z,coord]
  push_cast
  ring

theorem row12 : outputAt τ ρ c L s .r12 = ↑(old τ ρ c L s).2.2.2 := by
  simp only [outputAt,quadG,project,lifts,base,sel,Pi.add_apply,Complex.ofReal_add,add_mul,Finset.sum_add_distrib]
  simp [Pi.single_apply,apply_ite Complex.ofReal,ite_mul]
  simp only [inputQuadrics,entry,forms,output,liftD,embed,writeSlots,contact,gRow,fRow,gBase,fBase,
    baseRow,a₀,a₁,a₂,digit,piD,center,yrow,Closing.Analytic.Polar.Xi,aux,Wa,Closing.Analytic.Polar.V,
    fullL₁,fullL₂,fullK₁,fullK₂,formL,formW,formK,baseL,baseK,baseW,Row.A,Row.F,Row.m,lifts,base]
  simp only [old,Starting.Homogeneous.system,Starting.Homogeneous.first,Starting.Infinity.clock,
    EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,G,xi,Starting.Concrete.L₁,Starting.Concrete.L₂,
    Starting.Concrete.K₁,Starting.Concrete.K₂,Starting.Concrete.J,Gf,Fst,Gl,affine,lin,uG,weighted,
    tab₁,tab₂,Table.m,onTypes,Triple.diff,digitRow,g,r₁,r₂,πd,
    Starting.Concrete.Form.add,Starting.Concrete.Form.sub,Starting.Concrete.Form.mul,
    Starting.Concrete.Form.smul,h,z,coord]
  push_cast
  ring
end C2.Transfer.Nominal
