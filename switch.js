(()=>{
 const menu=document.querySelector('details.switch')
 const title=menu.querySelector('summary')
 document.addEventListener('pointerdown',e=>{if(!menu.contains(e.target))menu.open=false})
 document.addEventListener('focusin',e=>{if(!menu.contains(e.target))menu.open=false})
 document.addEventListener('keydown',e=>{
   if(menu.open&&e.key==='Escape'){menu.open=false;title.focus();e.stopImmediatePropagation()}
   if(menu.contains(e.target)&&[' ','Enter'].includes(e.key))e.stopImmediatePropagation()
 },true)
 window.addEventListener('pageshow',()=>menu.open=false)
})()
